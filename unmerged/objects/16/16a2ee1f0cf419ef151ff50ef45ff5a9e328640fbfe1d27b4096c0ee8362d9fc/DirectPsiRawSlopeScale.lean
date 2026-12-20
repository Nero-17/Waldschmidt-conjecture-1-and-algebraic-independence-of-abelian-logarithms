import Q484.SignedFull.DirectPsiRawFlow
import Q484.SignedFull.DirectPsiRowCost
import Q484.Scales.LogScale
namespace Q484.Signed.Direct
open Q484.Local Q484.Smooth Q484.Scales NumberField Filter
open scoped NumberField Classical

theorem psiRawSlope_average (d v w : ℕ) (C : ℝ) {F : Type} [Field F] [NumberField F]
    (A : InfinitePlace F → ℝ) :
    coefficientCost ∅ (fun _ => 0) (fun l => psiRawSlope d v w C (A l)) =
      psiRawSlope d v w C (coefficientCost ∅ (fun _ => 0) A) := by
  unfold psiRawSlope
  rw [coefficientCost,coefficientCost,Finset.sum_empty,zero_add,Finset.sum_empty,zero_add]
  simp only [mul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,infinite_weight_normalized,one_mul,Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem psiRawSlopeScale (d v w b : ℕ) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    ∀ (F : Type) [Field F] [NumberField F] (A : InfinitePlace F → ℝ) (A' : ℝ),
    coefficientCost ∅ (fun _ => 0) A ≤ R^b → A' ≤ R^b →
    coefficientCost ∅ (fun _ => 0) A +
      coefficientCost ∅ (fun _ => 0) (fun l => psiRawSlope d v w C (A l)) +
      ((d:ℝ)+1)*Real.log 2 ≤ R^(b+1) ∧
    A'+psiRawSlope d v w C A'+((d:ℝ)+1)*Real.log 2 ≤ R^(b+1) := by
  let K := Real.log (1 + v*C*((w:ℝ)+1)*d) + ((d:ℝ)+1)*Real.log 2
  filter_upwards [smooth_top.eventually (eventually_ge_atTop 1),
    smooth_top.eventually (eventually_ge_atTop (1+(w:ℝ)+max 0 K))] with m hr hk
  intro R F _ _ A A' hA ha
  have bound (x : ℝ) (hx : x ≤ R^b) :
      x+psiRawSlope d v w C x+((d:ℝ)+1)*Real.log 2 ≤ R^(b+1) := by
    have h1 : 1 ≤ R^b := one_le_pow₀ hr
    have h2 : K ≤ max 0 K * R^b := (le_max_right _ _).trans
      (le_mul_of_one_le_right (le_max_left _ _) h1)
    change 1+(w:ℝ)+max 0 K ≤ R at hk
    have h3 := mul_le_mul_of_nonneg_right hk (zero_le_one.trans h1)
    rw [pow_succ]
    unfold psiRawSlope
    unfold K at h2 h3
    linarith only [hx,h2,h3,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg w)]
  rw [psiRawSlope_average]
  exact ⟨bound _ hA,bound _ ha⟩

#print axioms psiRawSlope_average
#print axioms psiRawSlopeScale
end Q484.Signed.Direct
