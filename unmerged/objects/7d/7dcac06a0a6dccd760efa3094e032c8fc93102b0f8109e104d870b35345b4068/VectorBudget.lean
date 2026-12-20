import Q484.AddChange.Weighted

namespace Q484.HeightFull
open NumberField Q484.Local Q484.AddChange

variable {F : Type*} [Field F] [NumberField F]

theorem vectorBudget (n M : ℕ) (hn : 0 < n) (hM : 0 < M)
    {d C H : ℝ} (hd : 0 ≤ d) (_hC : 0 ≤ C)
    (lam : FinitePlace F → ℝ) (mu : InfinitePlace F → ℝ)
    (_hlam : ∀ v, 0 ≤ lam v) (_hmu : ∀ v, 0 ≤ mu v)
    (hcost : ∀ s, coefficientCost s lam mu ≤ H) (s : Finset (FinitePlace F)) :
    coefficientCost s (fun v => Real.log ((v (M : F))⁻¹) +
      d * (lam v + (Real.log ((v (M : F))⁻¹) + Real.log ((v (n : F))⁻¹))))
      (fun v => C + d * mu v) ≤ Real.log M + d * (H + (Real.log M + Real.log n)) + C := by
  refine (weighted s lam mu M n hM hn d C hd).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (hcost s) hd]

private theorem scaledVectorCost (s : Finset (FinitePlace F)) (u : FinitePlace F → ℝ)
    (w : InfinitePlace F → ℝ) (d : ℝ) :
    coefficientCost s (fun v => d * u v) (fun v => d * w v) = d * coefficientCost s u w := by
  unfold coefficientCost
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl fun v _ => by ring
  · exact Finset.sum_congr rfl fun v _ => by ring

theorem vectorPivotBudget {H B : ℝ}
    (lam : FinitePlace F → ℝ) (mu : InfinitePlace F → ℝ)
    (f : FinitePlace F → ℝ) (g : InfinitePlace F → ℝ)
    (hcost : ∀ s, coefficientCost s lam mu ≤ H)
    (hcost' : ∀ s, coefficientCost s f g ≤ B) (s : Finset (FinitePlace F)) :
    coefficientCost s (fun v => 3*lam v + 2*f v) (fun v => 3*mu v + 2*g v + 4) ≤
      3*H + 2*B + 4 := by
  have h₀ : coefficientCost s (fun _ => 0) (fun _ => 4) = 4 := by
    unfold coefficientCost
    rw [← Finset.sum_mul, infinite_weight_normalized]
    simp
  have h := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (hcost s) (by norm_num : (0:ℝ) ≤ 3))
    (mul_le_mul_of_nonneg_left (hcost' s) (by norm_num : (0:ℝ) ≤ 2))) h₀.le
  rw [← scaledVectorCost, ← scaledVectorCost, ← coefficientCost_add, ← coefficientCost_add] at h
  simpa only [add_zero] using h

#print axioms vectorBudget
#print axioms vectorPivotBudget
end Q484.HeightFull
