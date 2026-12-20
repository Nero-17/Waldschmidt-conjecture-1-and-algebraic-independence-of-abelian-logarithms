import Q484.SignedFull.DirectPsiRawArch
import Q484.SignedFull.DirectPsiRowCost
namespace Q484.Signed.Direct
open NumberField Q484.Local Q484.Smooth
open scoped NumberField
variable {F : Type} [Field F] [NumberField F]
theorem psiRawArchCost (d D J : ℕ) (H : ℝ) (A B : InfinitePlace F → ℝ) :
    coefficientCost ∅ (fun _ => 0) (fun v => psiRawArchPrice d D J H (A v) (B v)) =
      psiRawArchPrice d D J H (coefficientCost ∅ (fun _ => 0) A)
        (coefficientCost ∅ (fun _ => 0) B) := by
  simp only [coefficientCost, Finset.sum_empty, zero_add, psiRawArchPrice,
    mul_add, Finset.sum_add_distrib]
  simp only [← mul_assoc, ← Finset.sum_mul, infinite_weight_normalized, one_mul]
  simp only [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
#print axioms psiRawArchCost
end Q484.Signed.Direct
