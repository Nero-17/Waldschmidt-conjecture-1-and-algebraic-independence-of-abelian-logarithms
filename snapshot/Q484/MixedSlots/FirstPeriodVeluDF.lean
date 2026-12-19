import Q484.Crystal.ExceptionNeroFirstQuotientAction
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Q484.MixedSlots
open Q484.Crystal.NeroFirstCopy

variable {F : Type*} [Field F] [Algebra F ℂ]

noncomputable def firstPeriodVeluDF (A : Matrix (Fin 2) (Fin 2) F) (m : ℕ) :
    (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) where
  toFun z := (algebraMap F ℂ ((m : F) * A 0 0) * z.1 +
              algebraMap F ℂ ((m : F) * A 0 1) * z.2,
              algebraMap F ℂ ((m : F) * A 1 0) * z.1 +
              algebraMap F ℂ ((m : F) * A 1 1) * z.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp <;> ring

theorem firstPeriodVeluDFColumns {ι : Type*}
    (A : ι × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (zeroEntry : ∀ l, A l 0 1 = 0) :
    let df := fun l : ι × Fin 4 => firstPeriodVeluDF (A l) (firstQuotientScale l.2)
    (∀ l, df l (1,0) = (algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0),
        algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 1 0))) ∧
    (∀ l, df l (0,1) = (0,algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 1 1))) := by
  dsimp only
  constructor <;> intro l <;> simp [firstPeriodVeluDF, zeroEntry]

theorem firstPeriodVeluDFOrigin (A : Matrix (Fin 2) (Fin 2) F) (m : ℕ) :
    HasFDerivAt (firstPeriodVeluDF A m) (firstPeriodVeluDF A m).toContinuousLinearMap
      (0 : ℂ × ℂ) :=
  (firstPeriodVeluDF A m).toContinuousLinearMap.hasFDerivAt

#print axioms firstPeriodVeluDFColumns
#print axioms firstPeriodVeluDFOrigin
end Q484.MixedSlots
