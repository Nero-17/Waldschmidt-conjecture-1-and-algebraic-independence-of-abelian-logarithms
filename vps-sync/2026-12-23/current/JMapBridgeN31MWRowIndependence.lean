import U16MordellRegulatorRows
import Q484.Height.Regulator
import Q484.Signed.Independence
import Q484.SignedDirection.Rational
import Q484.SignedFull.MordellIndex

namespace Q484.Signed
open Module Q484.Height
open scoped Matrix Classical TensorProduct
noncomputable section

variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- N31_a 非 CM 支路在三角换元后调用 n31MWRowIndependence。用同一塔的
F 矩阵确定系数域，以实际极化对称性消去 hH，以原联合独立性消去 joint，
以该域内的斜率、行首和配对常数消去 sc、wt、δ 及其像等式。
返回的 x、y 仍为原 reg 的坐标，供下游行比调用。 -/
theorem n31MWRowIndependence
    {L W : Type} {p : ℕ} [Fact p.Prime] [Field L] [CharZero L]
    [AddCommGroup W] [Module L W]
    (base : Basis (Fin (finrank ℤ Wq.Point)) ℤ (Wq.Point ⧸ Submodule.torsion ℤ Wq.Point))
    (points : Fin (finrank ℤ Wq.Point) → Wq.Point)
    (lifted : ∀ i, (Submodule.torsion ℤ Wq.Point).mkQ (points i) = base i)
    (incl : ℚ_[p] →ₐ[ℚ] L) (q : Wq.Point →+ ℚ_[p]) {height : Wq.Point → ℚ_[p]}
    {localHeight : Wq.Point → ℚ_[p]} (hhgt : BernardiNormalized localHeight height)
    (hrank : 0 < finrank ℤ Wq.Point)
    (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
    (A B C D : ℚ_[p]) (ht : A + D = (a : ℚ_[p]) / p)
    (hd : A * D - B * C = 1 / (p : ℚ_[p]))
    (F : Module.End L W) (ω η : W)
    (hω : F ω = incl A • ω + incl B • η)
    (hη : F η = incl C • ω + incl D • η)
    (basis : W ≃ₗ[L] (Fin 2 → L)) (bω : basis ω = ![1,0]) (bη : basis η = ![0,1])
    (α β : L) (hs : α + β = (a : L)) (hm : α * β = (p : L))
    (d₀ : ℚ_[p]) (hd₀ : d₀ ≠ 0)
    (pair : W →ₗ[L] W →ₗ[L] L) (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = incl d₀) (pηω : pair η ω = -incl d₀)
    (reg : W)
    (raw : regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl) ω η pair
      ((mordell_basis Wq.Point base points lifted).choose.map (Submodule.topEquiv).symm)
      reg ((Submodule.span ℤ (Set.range points)).toAddSubgroup.index : L)) :
    let m := (Submodule.span ℤ (Set.range points)).toAddSubgroup.index
    let d := incl d₀
    let P := fun i => points (finCongr (mordell_finrank Wq.Point) i)
    let logs := fun i => incl (q (P i))
    let H := Matrix.of fun i j => incl (heightPolar height (P i) (P j))
    let M := signedMatrix (p : ℚ_[p]) (a : ℚ_[p])
    let c := fun i => signedSlope A B (M i 0) (M i 1)
    let K := IntermediateField.adjoin ℚ
      ({z : L | IsAlgebraic ℚ z} ∪ {incl A, incl B, incl C, incl D})
    let V := fun i => pair reg (η + incl (c i) • ω) / pair ω (η + incl (c i) • ω)
    ∀ (h : Sym2 (Fin (finrank ℚ MW)) → L),
      (Matrix.of fun i j => h s(i,j)) = H →
      AlgebraicIndependent K (Sum.elim logs h) →
      ∀ (sc wt : Fin 2 → K) (δ : K),
      (∀ i, algebraMap K L (sc i) = incl (c i)) →
      (∀ i, algebraMap K L (wt i) = incl (M i 0)) →
      algebraMap K L δ = d →
      AlgebraicIndependent K (fun b : Bool => if b then V 1 else V 0) ∧
      ∃ x y : L, reg = x • ω + y • F ω ∧
        Transcendental K ((incl (M 0 0) * x + incl (M 0 1) * y) /
          (incl (M 1 0) * x + incl (M 1 1) * y)) := by
  intro m d P logs H M c K V h hH joint sc wt δ hsc hwt hδ
  obtain ⟨mn, ml, dn, _, _, sep, x, y, coord, rows⟩ :=
    u16MordellRegulatorRows Wq base points lifted incl q hhgt hrank hp a ha A B C D ht hd
      F ω η hω hη basis bω bη α β hs hm d₀ hd₀ pair pω pη pωη pηω reg raw
  have rk : 0 < finrank ℚ MW := by rw [mordell_finrank]; exact hrank
  letI : Nonempty (Fin (finrank ℚ MW)) := ⟨⟨0,rk⟩⟩
  have hi := regulator_independent K logs h joint
  rw [hH] at hi
  have ne : sc 0 ≠ sc 1 := by
    intro e
    apply sep
    apply incl.injective
    exact (hsc 0).symm.trans ((congrArg (algebraMap K L) e).trans (hsc 1))
  let t := (-2 / δ) ^ Fintype.card (Fin (finrank ℚ MW)) / (m : K)^2
  have td : δ ≠ 0 := by intro e; apply dn; change d = 0; rw [← hδ, e, map_zero]
  have tm : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr mn
  have tn : t ≠ 0 := by unfold t; exact div_ne_zero (pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr (by norm_num)) td)) (pow_ne_zero _ tm)
  have val (i : Fin 2) : V i = algebraMap K L t *
      (H.det + algebraMap K L (sc i) * dotProduct logs (H.adjugate.mulVec logs)) := by
    refine (rows i).2.2.1.trans ?_
    change ((-2 / d) • (H + incl (c i) • Matrix.vecMulVec logs logs)).det / (m : L)^2 = _
    unfold t
    rw [Matrix.det_smul, pencil_det, map_div₀, map_pow, map_div₀, map_neg, map_ofNat,
      hδ, map_pow, map_natCast, hsc, div_mul_eq_mul_div]
  have vi : AlgebraicIndependent K (fun b : Bool => if b then V 1 else V 0) := by
    simp only [val 1, val 0]
    exact signed_independent hi ne tn
  have wn (i : Fin 2) : wt i ≠ 0 := by
    obtain ⟨u, hu, eu⟩ := (rows i).1
    intro e
    apply PadicInt.coe_ne_zero.mpr hu.ne_zero
    apply incl.injective
    rw [eu]
    exact (hwt i).symm.trans (by rw [e, map_zero, map_zero])
  refine ⟨vi, x, y, coord, ?_⟩
  have tr := weighted_ratio_transcendental vi (wn 0) (wn 1)
  rw [hwt, hwt] at tr
  rw [(rows 0).2.2.2, (rows 1).2.2.2, ← (rows 0).2.2.1, ← (rows 1).2.2.1]
  exact tr

#print axioms n31MWRowIndependence
end
end Q484.Signed
