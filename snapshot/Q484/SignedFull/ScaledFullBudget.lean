import Q484.SignedFull.ScaledBudget
import Q484.Scales.GroupLower
import Q484.Scales.GroupSize

namespace Q484.Signed
open Filter Q484.Scales

noncomputable def scaledFullX (b : ℕ) (j : ℕ → ℕ) (t : ℕ) : ℝ :=
  (Real.log 2 / 20) / (32 * (count b t (j t) : ℝ) * Real.log (window b t (j t)))

theorem scaled_full_budget {b d : ℕ} {j : ℕ → ℕ} {a : ℝ}
    (hb : 0 < b) (hj : ∀ᶠ t in atTop, j t < d) (ha : 1 / (b : ℝ) ≤ a) :
    ∃ u : ℕ → ℕ,
    Tendsto (fun t => window b t (j t)) atTop atTop ∧
    Tendsto (fun t => (degree b t (j t) : ℝ)) atTop atTop ∧
    (∀ᶠ t in atTop, 0 < count b t (j t) ∧ 0 < window b t (j t) ∧
      ∀ p ∈ scaledPool b j t, window b t (j t) ≤ p) ∧
    (∀ᶠ t in atTop, 8 * (count b t (j t) * u t) ≤ (scaledPool b j t).card ∧
      (∀ p ∈ scaledPool b j t, scaledX b j t ≤ 1 / (p : ℝ)) ∧
      0 ≤ scaledFullX b j t ∧ scaledFullX b j t ≤ 1 ∧
      scaledFullX b j t ≤ (u t : ℝ) * scaledX b j t ∧
      1 * (degree b t (j t) : ℝ) ^ (-a / 2) ≤ (scaledFullX b j t / 2) ^ count b t (j t)) := by
  classical
  have hy := window_top_stages hb hj
  have hD := degree_top_stages hb hj
  have hc : 0 < Real.log 2 / 20 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hc1 : Real.log 2 / 20 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlog : Tendsto (fun t => Real.log (window b t (j t) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hy)
  let P (t k : ℕ) := 8 * (count b t (j t) * k) ≤ (scaledPool b j t).card ∧
      0 ≤ scaledFullX b j t ∧ scaledFullX b j t ≤ 1 ∧
      scaledFullX b j t ≤ (k : ℝ) * scaledX b j t
  have supply : ∀ᶠ t in atTop, ∃ k : ℕ, P t k := by
    filter_upwards [hy.eventually eventually_prime_density, hlog.eventually (eventually_ge_atTop 1),
      exceptional_budget hb hj (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 16 by norm_num),
      hy.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1] with t hden hl hcard ht ht'
    apply group_size _ hc hc1 _ _ _ ht (pow_pos ht' _) hl
    · rwa [mul_div_assoc]
    · rw [one_mul] at hcard
      have h : 16 * (count b t (j t) : ℝ) ≤ ((scaledPool b j t).card : ℝ) := by
        unfold scaledPool
        linarith
      exact_mod_cast h
  let u := fun t => if h : ∃ k, P t k then h.choose else 0
  refine ⟨u,hy,tendsto_natCast_atTop_atTop.comp hD,?_,?_⟩
  · filter_upwards [eventually_ge_atTop 1, hy.eventually (eventually_ge_atTop 1)] with t h ht
    exact ⟨pow_pos h _,ht,fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le⟩
  filter_upwards [supply,group_lower hb hc ha hj] with t h lower
  have hu : P t (u t) := by
    unfold u
    rw [dif_pos h]
    exact h.choose_spec
  refine ⟨hu.1,?_,hu.2.1,hu.2.2.1,hu.2.2.2,by rw [one_mul]; exact lower⟩
  intro p hp
  obtain ⟨hl,hm⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
  apply one_div_le_one_div_of_le (by exact_mod_cast (show 0 < p by omega))
  exact_mod_cast hm

end Q484.Signed
