import Q484.Local.CoefficientHeight
import Q484.AddChange.IntegerCost

namespace Q484.Mixed
open Q484.Local Q484.AddChange NumberField

variable {F : Type} [Field F] [NumberField F]

theorem trueTorusCost (s : Finset (FinitePlace F)) (f : FinitePlace F → ℝ)
    (a : InfinitePlace F → ℝ) (J : ℕ) (A B : ℝ) :
    coefficientCost s (fun v => A * f v + Real.log ((v (J.factorial : F))⁻¹))
      (fun v => A * a v + J * Real.log (max 1 B)) ≤
    A * coefficientCost s f a + Real.log (J.factorial : ℝ) + J * Real.log (max 1 B) := by
  have scale : coefficientCost s (fun v => A * f v) (fun v => A * a v) =
      A * coefficientCost s f a := by
    rw [coefficientCost, coefficientCost, mul_add, Finset.mul_sum, Finset.mul_sum]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun _ _ => by ring)
      (Finset.sum_congr rfl fun _ _ => by ring)
  rw [coefficientCost_add, scale, add_assoc]
  refine add_le_add le_rfl ?_
  rw [coefficientCost, ← Finset.sum_mul, infinite_weight_normalized, one_mul]
  exact add_le_add (integerCost_le J.factorial (Nat.factorial_pos _) s) le_rfl

end Q484.Mixed
