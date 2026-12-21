import Q484.HeightFull.N7CorrectedSource23

namespace Q484.HeightFull
open scoped BigOperators

theorem n7SourceWeights24 {T U₀ : Type} [Fintype T] {d : ℕ}
    (χ : U₀ → T → ℤ) (weights : U₀ → Fin d → ℤ)
    {M V U : ℝ} (hM : 0 ≤ M)
    (charge : (Fintype.card T : ℝ) * M ≤ U)
    (hc : ∀ u i, |(χ u i : ℝ)| ≤ M)
    (hw : ∀ u i, |(weights u i : ℝ)| ≤ V) :
    0 ≤ U ∧ (∀ u, (∑ i, |(χ u i : ℝ)|) ≤ U) ∧
      (∀ u i, |(weights u i : ℝ)| ≤ V) := by
  refine ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) hM) charge, ?_, hw⟩
  intro u
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc u i))
  simpa using charge

theorem n7SourceBudget24 (n c : ℕ) {aMax reserve arch : ℝ}
    (ha : 0 ≤ aMax)
    (hr : 1 + c * (((n : ℝ)+1)^c * (((n : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ reserve)
    (harch : aMax + reserve ≤ arch) :
    (2:ℝ)^aMax + c * (((n:ℝ)+1)^c * ((2:ℝ)^aMax * ((n:ℝ)+1)^c + 1)) ≤
      (2:ℝ)^arch := by
  have h : (1:ℝ) ≤ (2:ℝ)^aMax :=
    Real.one_le_rpow (by norm_num) ha
  calc
    _ ≤ (2:ℝ)^aMax + c * (((n:ℝ)+1)^c * ((2:ℝ)^aMax * ((n:ℝ)+1)^c + (2:ℝ)^aMax)) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (by positivity))
        (by positivity))
    _ = (2:ℝ)^aMax * (1 + c * (((n : ℝ)+1)^c * (((n : ℝ)+1)^c + 1))) := by ring
    _ ≤ (2:ℝ)^aMax * (2:ℝ)^reserve := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = (2:ℝ)^(aMax + reserve) := (Real.rpow_add (by norm_num : (0:ℝ) < 2) _ _).symm
    _ ≤ (2:ℝ)^arch := Real.rpow_le_rpow_of_exponent_le (by norm_num) harch

#print axioms n7SourceWeights24
#print axioms n7SourceBudget24
end Q484.HeightFull
