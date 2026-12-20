import Q484.SignedFull.DirectPsiInverse
import Q484.HeightFull.ChosenTotalIndex
import Q484.HeightGrid.HValue

namespace Q484.Signed.Direct
open MvPolynomial Q484.HeightGrid
noncomputable section
variable {V R F I J A K : Type} [CommRing R] [Field F] [NormedField K] [IsUltrametricDist K]

theorem psiInverse_chosenCut [Nonempty (MarkParam I J)] (i : I)
    (Z : ChosenTotalSeries I J A F) (hz : ∀ h, (PowerSeries.coeff h Z).IsHomogeneous h)
    (c : I → F) (cut : ℕ) :
    let P := psiInverse (.inr i) Z
    chosenPsiCut (chosenTotalTerms P) (chosenTotalCoeff P) chosenTotalIndex c cut =
      ∑ h ∈ Finset.range (cut+1), chosenTotalMap c (PowerSeries.coeff h
        (∑ n ∈ Finset.range cut,
          -(PowerSeries.C ((X (.inr i))^(n+1)) * (PowerSeries.X^(n+1) * Z^n)))) := by
  intro P
  rw [chosenTotalCut P (psiInverse_homogeneous _ Z hz)]
  refine Finset.sum_congr rfl fun h hh => ?_
  exact congrArg (chosenTotalMap c) (psiInverse_cut _ _ _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hh)))

theorem psiInverse_coeff_norm (i : V) (Z : PowerSeries (MvPolynomial V R))
    (σ : MvPolynomial V R →+* K) {M D r : ℝ} (hm : 0 ≤ M) (hd : 0 ≤ D) (hr : 0 ≤ r)
    (hc : ‖σ (X i)‖ ≤ D*r) (hM : D*M ≤ 1)
    (hz : ∀ h, ‖σ (PowerSeries.coeff h Z)‖ ≤ M*r^h) (h : ℕ) :
    ‖σ (PowerSeries.coeff h (psiInverse i Z))‖ ≤ D*r^h := by
  have hp (n k : ℕ) : ‖σ (PowerSeries.coeff k (Z^n))‖ ≤ M^n*r^k := by
    induction n generalizing k with
    | zero =>
      rw [pow_zero, PowerSeries.coeff_one]
      split
      · next he => subst k; simp
      · rw [map_zero,norm_zero]; positivity
    | succ n ih =>
      rw [pow_succ, PowerSeries.coeff_mul,map_sum]
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      intro j hj
      have he : j.1+j.2=k := by simpa using hj
      rw [map_mul,norm_mul]
      refine (mul_le_mul (ih j.1) (hz j.2) (norm_nonneg _) (by positivity)).trans ?_
      rw [mul_mul_mul_comm,← pow_add,he,pow_succ]
  rw [psiInverse,PowerSeries.coeff_mk,map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro n hn
  have ht : n+1 ≤ h := Finset.mem_range.mp hn
  rw [map_neg,norm_neg,map_mul,map_pow,norm_mul,norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc _) (hp _ _) (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = (D*M)^n * D * (r^(n+1) * r^(h-(n+1))) := by rw [mul_pow,mul_pow,pow_succ D]; ring
    _ ≤ D*r^h := by
      rw [← pow_add,Nat.add_sub_of_le ht]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hd (pow_le_one₀ (by positivity) hM)) (by positivity)

#print axioms psiInverse_chosenCut
#print axioms psiInverse_coeff_norm
end
end Q484.Signed.Direct
