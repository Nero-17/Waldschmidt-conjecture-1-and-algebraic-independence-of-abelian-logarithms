import Mathlib
open Filter Topology
namespace Q484.PackSeven

def powerBox (n J : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun _ : Fin n => Finset.range J)

theorem ultra_tail {α K : Type*} [NormedField K] [IsUltrametricDist K]
    (f : α → K) (hf : Summable f) (s : Finset α) (R : ℝ) (hR : 0 ≤ R)
    (hsmall : ∀ i ∉ s, ‖f i‖ ≤ R) :
    ‖(∑' i, f i) - ∑ i ∈ s, f i‖ ≤ R := by
  classical
  have hfinite : ∀ t : Finset α, (∀ i ∈ t, i ∉ s) → ‖∑ i ∈ t, f i‖ ≤ R := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simpa using hR
    | @insert i t hi ih =>
      intro ht
      rw [Finset.sum_insert hi]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        (hsmall i (ht i (Finset.mem_insert_self i t)))
        (ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))))
  have ht : Tendsto (fun t : Finset α => ∑ i ∈ t, f i) atTop (𝓝 (∑' i, f i)) := hf.hasSum
  apply le_of_tendsto ((ht.sub_const (∑ i ∈ s, f i)).norm)
  filter_upwards [eventually_ge_atTop s] with t hst
  have he : (∑ i ∈ t, f i) - ∑ i ∈ s, f i = ∑ i ∈ t \ s, f i :=
    sub_eq_iff_eq_add.mpr (Finset.sum_sdiff hst).symm
  change ‖(∑ i ∈ t, f i) - ∑ i ∈ s, f i‖ ≤ R
  rw [he]
  exact hfinite _ (fun i hi => (Finset.mem_sdiff.mp hi).2)

theorem power_box_tail {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    {n : ℕ} (J : ℕ) (b : (Fin n → ℕ) → K) (z : Fin n → K) (r B : ℝ)
    (hB : 0 ≤ B) (hb : ∀ m, ‖b m‖ * r ^ (∑ i, m i) ≤ B) (hz : ‖z‖ ≤ r / 2)
    (hs : Summable (fun m => ‖b m * ∏ i, z i ^ m i‖)) :
    ‖(∑' m, b m * ∏ i, z i ^ m i) -
        ∑ m ∈ powerBox n J, b m * ∏ i, z i ^ m i‖ ≤ B * (1 / 2 : ℝ)^J := by
  refine ultra_tail (fun m => b m * ∏ i, z i ^ m i) hs.of_norm (powerBox n J)
    _ (by positivity) ?_
  intro m hm
  have hdeg : J ≤ ∑ i, m i := by
    by_contra! h
    apply hm
    rw [powerBox, Fintype.mem_piFinset]
    intro i
    exact Finset.mem_range.mpr ((Finset.single_le_sum (f := m)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_lt h)
  have hp : (∏ i, ‖z i‖ ^ m i) ≤ (r / 2) ^ (∑ i, m i) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    have hr : 0 ≤ r / 2 := (norm_nonneg _).trans hz
    suffices h : ∀ s : Finset (Fin n), (∏ i ∈ s, ‖z i‖ ^ m i) ≤ ∏ i ∈ s, (r / 2) ^ m i from
      h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z i).trans hz) _)
        ih (Finset.prod_nonneg (fun _ _ => pow_nonneg (norm_nonneg _) _)) (pow_nonneg hr _)
  simp only [norm_mul, norm_prod, norm_pow]
  refine (mul_le_mul_of_nonneg_left hp (norm_nonneg (b m))).trans ?_
  rw [show r / 2 = r * (1/2 : ℝ) by ring, mul_pow, ← mul_assoc]
  exact mul_le_mul (hb m) (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) ≤ 1) hdeg) (by positivity) hB

end Q484.PackSeven

