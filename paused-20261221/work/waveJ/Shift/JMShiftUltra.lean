import Mathlib
namespace Q484.Main
variable {K ι : Type*} [NormedField K] [IsUltrametricDist K]
theorem jMShiftUnitTerm (s : Finset ι) (f : ι → K) (hs : ∑ i ∈ s, f i = 1) :
    ∃ i ∈ s, 1 ≤ ‖f i‖ := by
  classical
  by_contra! h
  have small : ∀ t : Finset ι, (∀ i ∈ t, ‖f i‖ < 1) → ‖∑ i ∈ t, f i‖ < 1 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      intro ht
      rw [Finset.sum_insert ha]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt (ht a (by simp)) (ih fun i hi => ht i (by simp [hi])))
  have bad := small s h
  rw [hs, norm_one] at bad
  exact lt_irrefl _ bad
theorem shift_ultra_term (s : Finset ι) (coeff value : ι → K)
    (hs : ∑ i ∈ s, coeff i * value i = 1) (cost : ℝ) (proximity : ι → ℝ)
    (hc : ∀ i ∈ s, ‖coeff i‖ ≤ (2 : ℝ)^cost)
    (hv : ∀ i ∈ s, ‖value i‖ ≤ (2 : ℝ)^(-proximity i)) :
    ∃ i ∈ s, proximity i ≤ cost := by
  obtain ⟨i, hi, h⟩ := jMShiftUnitTerm s (fun i => coeff i * value i) hs
  rw [norm_mul] at h
  have bound := h.trans (mul_le_mul (hc i hi) (hv i hi) (norm_nonneg _) (by positivity))
  refine ⟨i, hi, ?_⟩
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)] at bound
  by_contra! hn
  have lt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
    (show cost + -proximity i < 0 by linarith)
  rw [Real.rpow_zero] at lt
  exact (not_lt_of_ge bound) lt
end Q484.Main
#print axioms Q484.Main.shift_ultra_term
