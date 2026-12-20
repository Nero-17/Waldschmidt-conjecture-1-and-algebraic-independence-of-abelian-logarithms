import Q484.HeightFull.ChosenTotalUniform
namespace Q484.HeightGrid
open Finset.HasAntidiagonal
open scoped Classical
variable {d : ℕ} {K : Type} [NormedField K] [IsUltrametricDist K]
variable {P Q : PowerSeries (MvPowerSeries (Fin d) K)}
    {k : Fin d →₀ ℕ} {A B D : ℝ}
set_option maxHeartbeats 1600000

def ChosenLayerBound (k : Fin d →₀ ℕ) (A B : ℝ) (P : PowerSeries (MvPowerSeries (Fin d) K)) : Prop :=
  ∀ l : Fin d →₀ ℕ, (∃ j, l+j=k) → ∀ h, ‖MvPowerSeries.coeff l (PowerSeries.coeff h P)‖ ≤ A*B^l.degree

theorem ChosenLayerBound.mul (hp : ChosenLayerBound k A B P) (hq : ChosenLayerBound k D B Q)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hb : 0 ≤ B) : ChosenLayerBound k (A*D) B (P*Q) := by
  rintro l ⟨j,hj⟩ h
  rw [PowerSeries.coeff_mul,map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro p _
  rw [MvPowerSeries.coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro q hq'
  have eq : q.1 + q.2 = l := by simpa using hq'
  rw [norm_mul]
  refine (mul_le_mul (hp q.1 ⟨q.2+j,by rw [← add_assoc,eq,hj]⟩ p.1)
    (hq q.2 ⟨q.1+j,by rw [← add_assoc,add_comm q.2,eq,hj]⟩ p.2)
      (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← pow_add,← map_add,eq]

theorem chosenUniformLayers [CompleteSpace K] {ι : Type} [Fintype ι]
    (W : ι → PowerSeries (MvPowerSeries (Fin d) K)) (w : ι → MvPowerSeries (Fin d) K)
    (hs : ∀ i, chosenTotalSums (W i) (w i)) (hm : 0 < A)
    (h0 : ∀ i h, ‖MvPowerSeries.constantCoeff (PowerSeries.coeff h (W i))‖ ≤ A)
    (k : Fin d →₀ ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ i, ChosenLayerBound k A B (W i) := by
  have bound (i : ι) (l : Fin d →₀ ℕ) : ∃ b : ℝ, ∀ h,
      ‖MvPowerSeries.coeff l (PowerSeries.coeff h (W i))‖ ≤ b := by
    have t := (hs i l).summable.tendsto_atTop_zero
    exact t.norm.bddAbove_range.imp (fun b hb h => hb (Set.mem_range_self h))
  choose b hb using bound
  let s := Finset.univ (α := ι) ×ˢ antidiagonal k
  let B := (∑ p ∈ s, |b p.1 p.2.1|) / A + 1
  have hB : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  refine ⟨B,hB,?_⟩
  rintro i l ⟨j,hj⟩ h
  by_cases hzero : l = 0
  · subst l
    simpa [MvPowerSeries.coeff_zero_eq_constantCoeff] using h0 i h
  have ha : |b i l| ≤ ∑ p ∈ s, |b p.1 p.2.1| :=
    Finset.single_le_sum (f := fun p => |b p.1 p.2.1|) (fun _ _ => abs_nonneg _)
      (show (i,l,j) ∈ s by simpa [s] using hj)
  refine (hb i l h).trans ((le_abs_self _).trans (ha.trans ?_))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_self_pow₀ hB (mt (Finsupp.degree_eq_zero_iff _).mp hzero)) hm.le)
  unfold B
  rw [mul_add,mul_div_cancel₀ _ hm.ne']
  exact le_add_of_nonneg_right (by positivity)

#print axioms chosenUniformLayers
end Q484.HeightGrid
