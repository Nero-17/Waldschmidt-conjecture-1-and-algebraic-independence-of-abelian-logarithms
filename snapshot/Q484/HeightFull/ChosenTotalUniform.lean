import Q484.HeightFull.ChosenTotalProduct
namespace Q484.HeightGrid
open Finset.HasAntidiagonal Filter Topology
open scoped Classical
variable {d : ℕ} {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable {P : PowerSeries (MvPowerSeries (Fin d) K)} {a : MvPowerSeries (Fin d) K}
set_option maxHeartbeats 1500000

theorem chosenTotalSums.pow (hs : chosenTotalSums P a) (n : ℕ) :
    chosenTotalSums (P^n) (a^n) := by
  induction n with
  | zero => simpa using chosenTotalSums.C (1 : MvPowerSeries (Fin d) K)
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul hs

theorem chosenTotalSums.uniformPower (hs : chosenTotalSums P a)
    {M : ℝ} (hm : 0 < M) (h0 : ∀ h, ‖MvPowerSeries.constantCoeff (PowerSeries.coeff h P)‖ ≤ M)
    (k : Fin d →₀ ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n h : ℕ,
      ‖MvPowerSeries.coeff k (PowerSeries.coeff h (P^n))‖ ≤ M^n*B := by
  have bound (l : Fin d →₀ ℕ) : ∃ b : ℝ, ∀ h,
      ‖MvPowerSeries.coeff l (PowerSeries.coeff h P)‖ ≤ b := by
    have t := (hs l).summable.tendsto_atTop_zero
    exact t.norm.bddAbove_range.imp (fun b hb h => hb (Set.mem_range_self h))
  choose b hb using bound
  let s := antidiagonal k
  let B := max 1 (∑ p ∈ s, |b p.1|) / M + 1
  have hB : 1 ≤ B := by
    unfold B
    exact le_add_of_nonneg_left (div_nonneg (le_trans zero_le_one (le_max_left _ _)) hm.le)
  have hB0 := zero_le_one.trans hB
  have hb' (l : Fin d →₀ ℕ) (hl : ∃ j, l+j=k) (h : ℕ) :
      ‖MvPowerSeries.coeff l (PowerSeries.coeff h P)‖ ≤ M*B^l.degree := by
    by_cases hzero : l = 0
    · subst l
      simpa [MvPowerSeries.coeff_zero_eq_constantCoeff] using h0 h
    obtain ⟨j,hj⟩ := hl
    have ha : |b l| ≤ ∑ p ∈ s, |b p.1| :=
      Finset.single_le_sum (f := fun p => |b p.1|) (fun _ _ => abs_nonneg _)
        (show (l,j) ∈ s by simpa [s] using hj)
    refine (hb l h).trans ((le_abs_self _).trans (ha.trans ?_))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_self_pow₀ hB (mt (Finsupp.degree_eq_zero_iff _).mp hzero)) hm.le)
    unfold B
    rw [mul_add,mul_div_cancel₀ _ hm.ne']
    exact (le_max_right _ _).trans (le_add_of_nonneg_right (by positivity))
  have hp (n : ℕ) (l : Fin d →₀ ℕ) (hl : ∃ j, l+j=k) (h : ℕ) :
      ‖MvPowerSeries.coeff l (PowerSeries.coeff h (P^n))‖ ≤ M^n*B^l.degree := by
    induction n generalizing l h with
    | zero =>
      rw [pow_zero,pow_zero,PowerSeries.coeff_one]
      split
      · rw [MvPowerSeries.coeff_one]
        split
        · rw [norm_one,one_mul]
          exact one_le_pow₀ hB
        · rw [norm_zero]; positivity
      · rw [map_zero,norm_zero]; positivity
    | succ n ih =>
      rw [pow_succ,PowerSeries.coeff_mul,map_sum]
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      intro p _
      rw [MvPowerSeries.coeff_mul]
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      intro q hq
      obtain ⟨j,hj⟩ := hl
      have eq : q.1 + q.2 = l := by simpa using hq
      rw [norm_mul]
      refine (mul_le_mul (ih q.1 ⟨q.2+j,by rw [← add_assoc,eq,hj]⟩ p.1)
        (hb' q.2 ⟨q.1+j,by rw [← add_assoc,add_comm q.2,eq,hj]⟩ p.2)
          (norm_nonneg _) (by positivity)).trans ?_
      rw [mul_mul_mul_comm,← pow_add,← map_add,eq,pow_succ]
  exact ⟨B^k.degree,by positivity,fun n h => hp n k ⟨0,add_zero _⟩ h⟩
#print axioms chosenTotalSums.uniformPower
end Q484.HeightGrid
