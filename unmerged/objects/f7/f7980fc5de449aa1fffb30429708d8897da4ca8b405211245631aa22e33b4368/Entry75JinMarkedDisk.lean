import Q484.HeightDisk.LongGroupEquiv
import Q484.JointCrystal.Entry75JinMarkedAbscissa
import Q484.JointCrystal.Entry75JinMarkedCut
namespace Q484.HeightGrid
open Q484.Height Q484.Tensor
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable {k : Type} [Field k] [DecidableEq k] [DecidableEq K]
theorem entry75JinMarkedDisk (M : WeierstrassCurve K) (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] L] (g : K →+* L) [(M.map g).IsElliptic]
    (h1 : ‖g M.a₁‖ ≤ 1) (h2 : ‖g M.a₂‖ ≤ 1) (h3 : ‖g M.a₃‖ ≤ 1)
    (h4 : ‖g M.a₄‖ ≤ 1) (h6 : ‖g M.a₆‖ ≤ 1) :
    ∃ W T : PowerSeries L, LongWEquation (M.map g) W ∧
      derivative (X*T) = PowerSeries.subst (X*T) (longField (M.map g) W) ∧
      ∀ (A Y : M.toAffine.Point),
      let R := jetPointMap M g Y - jetPointMap M g A
      (R = 0 ∨ ∃ (x y : L) (h : (M.map g).toAffine.Nonsingular x y),
        R = .some x y h ∧ (p:ℝ)^12 ≤ ‖x‖) →
      ∃! q : parameterDisk p L,
        jetPointMap M g Y = jetPointMap M g A + longGroupPoint (M.map g) W T q.val := by
  obtain ⟨W,T,hw,ht,H,e,eq,mem⟩ := longGroupEquiv p (M.map g) h1 h2 h3 h4 h6
  refine ⟨W,T,hw,ht,?_⟩
  intro A Y R hr
  let b : H := ⟨R,(mem R).mpr hr⟩
  refine ⟨e.symm b,?_,?_⟩
  · dsimp only
    rw [← eq,e.apply_symm_apply]
    exact sub_eq_iff_eq_add'.mp rfl
  · intro q h
    dsimp only at h
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    rw [eq]
    exact (sub_eq_iff_eq_add'.mpr h).symm
#print axioms entry75JinMarkedDisk
end Q484.HeightGrid
