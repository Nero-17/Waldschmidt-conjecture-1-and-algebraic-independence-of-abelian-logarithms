import Q484.Crystal.PairRealDeltaNe23
import Q484.MixedSlots.ThreeShiftPeriods

namespace Q484.Crystal
open Q484.JointCrystal Q484.MixedSlots NeroFirstCopy
open scoped Classical

theorem pairRealCupDet23 {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    [Algebra L ℂ] {E : Fin 3 → WeierstrassCurve.Affine K}
    (d : ∀ i, CurveBetti (E i) L)
    (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])
    (i₀ : Fin 3) (Λ' q' : Fin 4 → ℤ × ℤ →+ ℂ)
    (hΩ' : ∀ l, (!![Λ' l (1,0),Λ' l (0,1);q' l (1,0),q' l (0,1)] :
      Matrix (Fin 2) (Fin 2) ℂ).det = 2 * Real.pi * Complex.I)
    {J : Type} {k D : ℕ} (w : J → Fin k → Fin 1 × Fin 4) (first : Fin k)
    (e : Coord (Fin 1) J ≃ Fin D) :
    let δ := (2 * Real.pi * Complex.I : ℂ)
    let Ω₀ := threeShiftPeriods d hi i₀
    let Ω' := fun l : Fin 1 × Fin 4 =>
      (!![Λ' l.2 (1,0),Λ' l.2 (0,1);q' l.2 (1,0),q' l.2 (0,1)] : Matrix (Fin 2) (Fin 2) ℂ)
    δ ≠ 0 ∧ (receiveMatrix e δ (fun _ => δ • Ω₀⁻¹)).det ≠ 0 ∧
      (physical w first (fun l => δ • (Ω' l)⁻¹) e).det ≠ 0 := by
  intro δ Ω₀ Ω'
  refine pairRealDeltaDet23 w first e Ω₀ Ω' (isUnit_iff_ne_zero.mpr
    (threeShiftPeriods_det d hi i₀)) ?_
  intro l
  apply isUnit_iff_ne_zero.mpr
  exact (hΩ' l.2).trans_ne pairRealDeltaNe23

#print axioms pairRealCupDet23
end Q484.Crystal
