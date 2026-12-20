import Q484.HeightGrid.CanonicalFrame
import Q484.HeightFull.TwistComplex

namespace Q484.Height
open Q484.HeightGrid Matrix

theorem rankStopStagePeriod (Ω : Matrix (Fin 2) (Fin 2) ℂ) (hΩ : Ω.det = twistTau) :
    let U := Ω.adjugate
    let hτ : U.det ≠ 0 := (twist_det Ω hΩ).trans_ne Q484.Mixed.complexTorusPeriod_ne
    let T := canonicalFrame U hτ
    (∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • T.symm v)) ∧
    (∀ v : ℂ × ℂ, Ω *ᵥ periodPair v = periodPair (T v)) := by
  intro U hτ T
  have hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • T.symm v) :=
    (exists_frame U hτ).choose_spec
  refine ⟨hU, fun v => ?_⟩
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det U).mpr (isUnit_iff_ne_zero.mpr hτ))
  apply hinj
  rw [hU (T v), LinearEquiv.symm_apply_apply, Matrix.mulVec_mulVec]
  change (Ω.adjugate * Ω) *ᵥ pairEquiv v = pairEquiv (Ω.adjugate.det • v)
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, map_smul, twist_det Ω hΩ, hΩ]

#print axioms rankStopStagePeriod
end Q484.Height

