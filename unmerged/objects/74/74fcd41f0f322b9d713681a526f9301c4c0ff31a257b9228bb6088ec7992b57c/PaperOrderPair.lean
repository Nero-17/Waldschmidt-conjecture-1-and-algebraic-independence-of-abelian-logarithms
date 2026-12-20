import Q484.ChartPhysical.SignedBasis
import Q484.ChartPhysical.SignedCorrected
import Q484.TraceNext.LiftCell

namespace Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.FourierCut Q484.TraceNext
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

private theorem restoreBox {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (e : X ≃ Y)
    (A E P Q : Matrix X X ℂ) (U : Matrix Y X ℂ) (V : Matrix X Y ℂ)
    (B C : Matrix Y Y ℂ) (hP : P = V.submatrix id e)
    (hPQ : P * Q = 1) (hVU : V * U = 1) (hUV : U * V = 1)
    (he : U * (A - E) * V = B + C) :
    ∃ L : Matrix X X ℂ, A - P * (B.submatrix e e) * Q = L + E ∧ L.rank ≤ C.rank := by
  have hQ : Q = U.submatrix e id := by
    have h₁ : P * U.submatrix e id = 1 := by
      rw [hP, Matrix.submatrix_mul_equiv, hVU]
      rfl
    calc
      Q = Q * (P * U.submatrix e id) := by rw [h₁, Matrix.mul_one]
      _ = U.submatrix e id := by rw [← Matrix.mul_assoc, mul_eq_one_comm.mp hPQ, Matrix.one_mul]
  have hb : P * B.submatrix e e * Q = V * B * U := by
    rw [hP, hQ, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rfl
  have ha : A - E = V * B * U + V * C * U := by
    have h := congrArg (fun W => V * W * U) he
    rw [← Matrix.mul_assoc V (U * (A - E)) V, ← Matrix.mul_assoc V U, hVU,
      Matrix.one_mul, Matrix.mul_assoc (A - E) V U, hVU, Matrix.mul_one,
      Matrix.mul_add, Matrix.add_mul] at h
    exact h
  refine ⟨V * C * U, ?_, (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)⟩
  rw [hb]
  rw [sub_eq_iff_eq_add] at ha ⊢
  rw [ha]
  abel

private theorem entryBound {X : Type} [Fintype X] [DecidableEq X] (A : Matrix X X ℂ)
    (i j : X) : ‖A i j‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := X) A‖ := by
  let x := WithLp.toLp 2 (fun t : X => if j = t then (1 : ℂ) else 0)
  have hx : ‖x‖ = 1 := by
    have h : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp [x]
      · intro t _ ht
        simp [x, Ne.symm ht]
    nlinarith [norm_nonneg x]
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := X) A
  have h : ‖(T x).ofLp i‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (f := fun t => ‖(T x).ofLp t‖ ^ 2)
      (fun t _ => sq_nonneg _) (Finset.mem_univ i)
  have he : (T x).ofLp i = A i j := by
    unfold T
    rw [Matrix.ofLp_toEuclideanCLM]
    simp [x, Matrix.mulVec, dotProduct]
  rw [he] at h
  have ht := T.le_opNorm x
  rw [hx, mul_one] at ht
  exact (le_of_sq_le_sq h (norm_nonneg _)).trans ht

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {d N J : ℕ} [NeZero N]
local notation "X" => JetIndex d J × G
local notation "Y" => JetIndex d J × (Fin d → Fin N)

theorem paperOrderPair (point : G → Fin d → ℝ) (χ : G → G →* ℂˣ)
    (q : G → Fin d → ZMod N) (hq : Function.Bijective q) (hχ : Function.Injective χ)
    (hphase : ∀ x : X, ∀ g, (χ x.2 g : ℂ) = realPhase (point g) (singleFreq q x))
    (M D : Matrix (Fin d) (Fin d) ℂ) (hDM : D * M = 1)
    {m L H bits R r : ℕ} {a u v : ℝ} (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N)
    (A : Matrix X X ℂ) (U : Matrix Y X ℂ) :
    let V := signedColumns J point (symbolDirections M)
      (frequency (N := N) (fun i : JetIndex d J => i.val))
    U * V = 1 → V * U = 1 → BoxOutput m L H bits R r a u v A U V →
    let e := fun x : X => (x.1, fun j => Q484.Readout.gridResidueEquiv N (q x.2 j))
    let cell := fun x : X => frequencyBox L R (e x)
    (∀ x y, cell x = cell y → ∀ j,
      (singleFreq q x j - singleFreq q y j).natAbs ≤ 3*(L*R^40)) ∧
    ∃ mat F E : Matrix X X ℂ,
      (∀ i j, mat i j ≠ 0 → cell i = cell j) ∧
      (∀ i j, ‖mat i j‖ ≤ (2 * (m : ℝ)^2 + 1)^d * 2^H) ∧
      A - simplexSampleU (RingHom.id ℂ) χ J M q * mat *
        simplexSampleD (RingHom.id ℂ) χ J D q = F + E ∧
      F.rank ≤ 2 * d * Fintype.card Y / R^40 + r ∧
      ∀ i j, ‖E i j‖ ≤ (Fintype.card X : ℝ) * (1 / 2 : ℝ)^bits := by
  intro V hUV hVU out e cell
  have bij : Function.Bijective e := by
    let f := Q484.Readout.gridResidueEquiv N
    let t := (Equiv.ofBijective q hq).trans (Equiv.piCongrRight fun _ => f)
    exact (Equiv.prodCongr (Equiv.refl (JetIndex d J)) t).bijective
  let p := Equiv.ofBijective e bij
  have hp : simplexSampleU (RingHom.id ℂ) χ J M q = V.submatrix id p := by
    apply Matrix.ext
    intro i x
    have hf : frequency (fun j : JetIndex d J => j.val) (e x) = singleFreq q x := by
      funext j
      change ((q x.2 j).val : ℤ) + ((N * x.1.val j : ℕ) : ℤ) = _
      simp [singleFreq]
    have hs : complexSymbol (symbolDirections M) axisFrequency (singleFreq q x) =
        simplexNode M (q x.2) x.1 := by
      rw [symbolDirections_mulVec, simplexNode]
      congr 1
      funext j
      simp [singleFreq]
    change (χ x.2 i.2 : ℂ) * multiJetColumn J (simplexNode M (q x.2) x.1) i.1 = V i (e x)
    simp only [V, signedColumns, Matrix.of_apply, hf, hs, hphase x i.2, multiJetColumn, jetCoeff]
  have hi : simplexSampleU (RingHom.id ℂ) χ J M q * simplexSampleD (RingHom.id ℂ) χ J D q = 1 :=
    (multiSample_inverse (simplexP (RingHom.id ℂ) χ) (simplexQ (RingHom.id ℂ) χ)
      (fun g (i : JetIndex d J) => simplexNode M (q g) i)
      (fun g => simplexInverse (simplexInterpolant D (q g)))
      (simplexFourier (RingHom.id ℂ) χ hχ).1 (fun g => simplexInterpolant_inverse M D hDM (q g))).2
  obtain ⟨E,B,C,he,hdiag,hc,he',_,hb,_⟩ := out
  obtain ⟨F,hf,hf'⟩ := restoreBox p A E _ _ U V B C hp hi hVU hUV he
  refine ⟨?_, B.submatrix p p,F,E,fun i j hij => Classical.byContradiction fun h => hij (hdiag (p i) (p j) h),
    fun i j => (entryBound B (p i) (p j)).trans hb,hf,hf'.trans hc,
    fun i j => (entryBound E i j).trans he'⟩
  intro x y h j
  have hx := congrArg Prod.fst h
  change x.1 = y.1 at hx
  have hy := congrFun (congrArg Prod.snd h) j
  have h₁ := (axis_partition hl hr hn).2.1 ((e x).2 j) ((e y).2 j) hy
  have h₂ := (axis_partition hl hr hn).2.1 ((e y).2 j) ((e x).2 j) hy.symm
  change (q x.2 j).val ≤ (q y.2 j).val + 3 * (L * R ^ 40) at h₁
  change (q y.2 j).val ≤ (q x.2 j).val + 3 * (L * R ^ 40) at h₂
  unfold singleFreq
  rw [hx]
  omega

end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.paperOrderPair
