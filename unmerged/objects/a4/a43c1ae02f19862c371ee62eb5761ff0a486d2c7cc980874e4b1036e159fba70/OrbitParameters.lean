import Q484.CMGrid25.OrbitCutoff
import Q484.CMGrid25.OrbitScale
import Q484.CMGrid25.Budget
import Q484.Main.PrimeStability
import Q484.Scales.Assembly
import Q484.Scales.Negligible

namespace Q484.Height
open Q484.Main Q484.Stopping Q484.Scales Filter

theorem orbit_window_parameters {b d : ℕ} (hb : 0 < b) {j : ℕ → ℕ}
    (hj : ∀ᶠ t in atTop, j t < d)
    (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (hpool : ∀ᶠ t in atTop, pool t = primeWindowSet (window b t (j t)))
    (A : ℕ) {a : ℝ} (ha : 1 / (b : ℝ) ≤ a) :
    ∃ (u : ℕ → ℕ) (x : ℕ → ℝ),
      (∀ᶠ t in atTop, ∀ i < j t, cutoff b t i ≤ (2:ℤ)^(count b t (j t))) ∧
      (∀ᶠ t in atTop, (pool t).Nonempty) ∧
      (∀ q : ℕ, ∀ᶠ t in atTop, 2*(q + count b t (j t) * A) ≤ (pool t).card) ∧
      Tendsto (fun t => window b t (j t)) atTop atTop ∧
      Tendsto (fun t => (degree b t (j t) : ℝ)) atTop atTop ∧
      (∀ᶠ t in atTop, 0 < count b t (j t) ∧ 0 < window b t (j t) ∧
        ∀ p ∈ pool t, window b t (j t) ≤ p) ∧
      ∀ᶠ t in atTop,
        let y := window b t (j t)
        let r := count b t (j t)
        8 * (r * u t) ≤ (pool t).card ∧
        (∀ p ∈ pool t, 1 / (2 * y : ℝ) ≤ 1 / (p : ℝ)) ∧
        0 ≤ x t ∧ x t ≤ 1 ∧ x t ≤ u t * (1 / (2 * y : ℝ)) ∧
        1 * (degree b t (j t) : ℝ) ^ (-a / 2) ≤ (x t / 2) ^ r := by
  have hc : 0 < Real.log 2 / 20 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hc1 : Real.log 2 / 20 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have lower : ∀ᶠ t in atTop, ∀ p ∈ pool t, window b t (j t) ≤ p := by
    filter_upwards [hpool] with t he
    rw [he]
    exact fun _ hp => (primeWindow_mem hp).1.le
  have supply : ∀ᶠ t in atTop,
      let y := window b t (j t)
      (∀ p ∈ pool t, p ≤ 2*y) ∧ Real.log 2 / 20 * y / Real.log y ≤ (pool t).card ∧
      16 * count b t (j t) ≤ (pool t).card := by
    filter_upwards [hpool, primeWindow_supply hb hj] with t he hs
    rw [he]
    exact ⟨fun _ hp => (primeWindow_mem hp).2.1, hs⟩
  have hp : ∀ᶠ t in atTop, (pool t).Nonempty := by
    filter_upwards [supply, eventually_ge_atTop 1] with t hs ht
    exact Finset.card_pos.mp (lt_of_lt_of_le (Nat.mul_pos (by decide)
      (show 0 < count b t (j t) from pow_pos ht _)) hs.2.2)
  have many : ∀ q : ℕ, ∀ᶠ t in atTop,
      2*(q + count b t (j t) * A) ≤ (pool t).card :=
    fun q => (orbit_pool_budget hb hc hj pool (supply.mono fun _ hs => hs.2.1)
      q A).mono fun _ hs => hs.1
  have hH : ∀ᶠ t in atTop, ∀ i < j t, cutoff b t i ≤ (2:ℤ)^(count b t (j t)) :=
    (eventually_ge_atTop 1).mono fun _ ht => cm_preceding_cutoff hb ht
  have hD : Tendsto (fun t => (degree b t (j t) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (degree_top_stages hb hj)
  have bounds : ∀ᶠ t in atTop, 0 < count b t (j t) ∧ 0 < window b t (j t) ∧
      ∀ p ∈ pool t, window b t (j t) ≤ p := by
    filter_upwards [eventually_ge_atTop 1, lower] with t ht hl
    exact ⟨pow_pos ht _, pow_pos ht _, hl⟩
  obtain ⟨u, x, budget⟩ := marked_node_budget hb hc hc1 ha hj pool supply
  exact ⟨u, x, hH, hp, many, window_top_stages hb hj, hD, bounds, budget⟩

end Q484.Height
