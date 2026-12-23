import Q484.SignedDirection.Rational
import Q484.Height.Descent

namespace Q484.Signed
open Module Q484.Height
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {K L k : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
  [Field k] [CharZero k] [Algebra k L]

private theorem u16MarkedPullback {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (n : ℕ) (hn : 0 < n) (q qn : I → L) (H Hn : Matrix I I L)
    (symm : ∀ i j, H i j = H j i)
    (sq : ∀ i, qn i = (n : L) * q i)
    (sh : ∀ i j, Hn i j = (n : L)^2 * H i j)
    (i j : Sym2 I → I) (rep : ∀ z, s(i z,j z) = z)
    (t : I → L) (g : Sym2 I → L) (β : k)
    (formula : ∀ z, Hn (i z) (j z) = g z - t (i z) * qn (j z) -
      algebraMap k L β * qn (i z) * qn (j z))
    (marked : AlgebraicIndependent k (Sum.elim (Sum.elim qn t) g))
    (F : Subfield L) (fq : ∀ a, qn a ∈ F) (ft : ∀ a, t a ∈ F)
    (fg : ∀ z, g z ∈ F) (fb : algebraMap k L β ∈ F) :
    AlgebraicIndependent k (fun u : Bool => if u then dotProduct q (H.adjugate.mulVec q)
      else H.det) ∧ dotProduct q (H.adjugate.mulVec q) ≠ 0 ∧
      H.det ∈ F ∧ dotProduct q (H.adjugate.mulVec q) ∈ F := by
  let h := fun z => H (i z) (j z)
  let hn' := fun z => Hn (i z) (j z)
  have joint := fine_joint qn t g hn' i j β formula marked
  have nk : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have nl : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let w : I ⊕ Sym2 I → k := Sum.elim (fun _ => (n : k)⁻¹) (fun _ => ((n : k)^2)⁻¹)
  have nw : ∀ z, w z ≠ 0 := by
    rintro (a|z)
    · exact inv_ne_zero nk
    · exact inv_ne_zero (pow_ne_zero 2 nk)
  have pull : (fun z => algebraMap k L (w z) * Sum.elim qn hn' z) = Sum.elim q h := by
    funext z
    rcases z with a|z
    · change algebraMap k L ((n : k)⁻¹) * qn a = q a
      rw [map_inv₀,map_natCast,sq,inv_mul_cancel_left₀ nl]
    · change algebraMap k L (((n : k)^2)⁻¹) * Hn (i z) (j z) = H (i z) (j z)
      rw [map_inv₀,map_pow,map_natCast,sh,inv_mul_cancel_left₀ (pow_ne_zero 2 nl)]
  have hi := jointScale _ w nw joint
  rw [pull] at hi
  have pair (a b : I) : h s(a,b) = H a b := by
    unfold h
    rcases Sym2.eq_iff.mp (rep s(a,b)) with ⟨e,f⟩|⟨e,f⟩
    · rw [e,f]
    · rw [e,f,symm b a]
  have mat : (Matrix.of fun a b => h s(a,b)) = H := by
    ext a b : 2
    exact pair a b
  have ind := regulator_independent k q h hi
  rw [mat] at ind
  have nz : dotProduct q (H.adjugate.mulVec q) ≠ 0 := by
    have tr : Transcendental k (dotProduct q (H.adjugate.mulVec q)) := ind.transcendental true
    intro eq
    rw [eq] at tr
    exact tr (show IsIntegral k (0 : L) from isIntegral_zero).isAlgebraic
  have fn : (n : L) ∈ F := natCast_mem F n
  have qmem (a : I) : q a ∈ F := by
    have v := F.mul_mem (F.inv_mem fn) (fq a)
    rwa [sq,inv_mul_cancel_left₀ nl] at v
  have hmem (z : Sym2 I) : h z ∈ F := by
    have v : Hn (i z) (j z) ∈ F := by
      rw [formula]
      exact F.sub_mem (F.sub_mem (fg z) (F.mul_mem (ft _) (fq _)))
        (F.mul_mem (F.mul_mem fb (fq _)) (fq _))
    have u := F.mul_mem (F.inv_mem (F.pow_mem fn 2)) v
    rw [sh,inv_mul_cancel_left₀ (pow_ne_zero 2 nl)] at u
    exact u
  refine ⟨ind,nz,pencil_coefficients_mem F H q ?_ qmem⟩
  intro a b
  rw [← pair a b]
  exact hmem _

variable {G : Type*} [AddCommGroup G] [Module.Finite ℤ G] {b h : G → K}
abbrev U16MWIndex (G : Type*) [AddCommGroup G] := Fin (finrank ℚ (ℚ ⊗[ℤ] G))

/- Conditional bridge to U16_a, lines 3487–3513 and 3693–3698. Use the
cofactor and both field memberships below at the recovery of the two c's.
N20 must realize hhgt and the marked triangular formula for the very same
multiples; N26 supplies marked over the chosen coefficient field. F contains
only the required marks and constant as hypotheses. The BPR forms here are
-h and -q²; their geometric identification and the de Rham normalization,
basis index and remaining JActualU16 inputs stay with the parent. -/
theorem u16MWPolarCofactor (rank : 0 < finrank ℤ G)
    (base : Basis (Fin (finrank ℤ G)) ℤ (G ⧸ Submodule.torsion ℤ G))
    (points : Fin (finrank ℤ G) → G)
    (lifted : ∀ i, (Submodule.torsion ℤ G).mkQ (points i) = base i)
    (incl : K →ₐ[ℚ] L) (q : G →+ K) (hhgt : BernardiNormalized b h)
    (n : ℕ) (hn : 0 < n)
    (i j : Sym2 (U16MWIndex G) → U16MWIndex G) (rep : ∀ z, s(i z,j z) = z)
    (t : U16MWIndex G → L) (g : Sym2 (U16MWIndex G) → L) (β : k) (F : Subfield L) :
    let P := fun a => points (finCongr (mordell_finrank G) a)
    let e := (mordell_basis G base points lifted).choose
    let Q := fun a => mordellLog q incl (e a)
    let H := Matrix.of fun a b => mordellHeight hhgt incl (e a) (e b)
    let Qn := fun a => incl (q (n • P a))
    let Hn := Matrix.of fun a b => incl (heightPolar h (n • P a) (n • P b))
    let bpr := fun (c : L) (x : G) => -incl (h x) - c * (incl (q x))^2
    (∀ z, Hn (i z) (j z) = g z - t (i z) * Qn (j z) -
      algebraMap k L β * Qn (i z) * Qn (j z)) →
    AlgebraicIndependent k (Sum.elim (Sum.elim Qn t) g) →
    (∀ a, Qn a ∈ F) → (∀ a, t a ∈ F) → (∀ z, g z ∈ F) → algebraMap k L β ∈ F →
    (∀ a, Qn a = (n : L) * Q a) ∧
    (∀ a b, Hn a b = (n : L)^2 * H a b) ∧
    (∀ c δ : L, (Matrix.of fun a b =>
      (bpr c (P a + P b) - bpr c (P a) - bpr c (P b)) / δ) =
      (-2 / δ) • (H + c • Matrix.vecMulVec Q Q)) ∧
    AlgebraicIndependent k (fun u : Bool => if u then dotProduct Q (H.adjugate.mulVec Q)
      else H.det) ∧ dotProduct Q (H.adjugate.mulVec Q) ≠ 0 ∧
      H.det ∈ F ∧ dotProduct Q (H.adjugate.mulVec Q) ∈ F := by
  intro P e Q H Qn Hn bpr formula marked fq ft fg fb
  letI : Nonempty (U16MWIndex G) :=
    ⟨⟨0,by rw [mordell_finrank G]; exact rank⟩⟩
  have qbase (a) : Q a = incl (q (P a)) := mordellLog_basis q incl base points lifted a
  have hbase (a b) : H a b = incl (heightPolar h (P a) (P b)) :=
    mordellHeight_basis hhgt incl base points lifted a b
  have sq (a) : Qn a = (n : L) * Q a := by
    unfold Qn
    rw [qbase,map_nsmul,map_nsmul,nsmul_eq_mul]
  have sh (a b) : Hn a b = (n : L)^2 * H a b := by
    change incl (heightPolar h (n • P a) (n • P b)) = _
    rw [hbase,heightPolar,heightPolar,← smul_add,bernardi_quad_nsmul h hhgt.1,
      bernardi_quad_nsmul h hhgt.1,bernardi_quad_nsmul h hhgt.1]
    simp only [map_div₀,map_sub,map_mul,map_pow,map_natCast,map_ofNat]
    ring
  have symm (a b) : H a b = H b a := mordellHeight_symm hhgt incl (e a) (e b)
  refine ⟨sq,sh,?_,u16MarkedPullback n hn Q Qn H Hn symm sq sh i j rep t g β
    formula marked F fq ft fg fb⟩
  intro c δ
  ext a b : 2
  change (bpr c (P a + P b) - bpr c (P a) - bpr c (P b)) / δ =
    (-2 / δ) * (H a b + c * (Q a * Q b))
  rw [hbase,qbase,qbase,heightPolar]
  simp only [bpr,map_add,map_sub,map_div₀,map_ofNat]
  ring

#print axioms u16MWPolarCofactor
end
end Q484.Signed
