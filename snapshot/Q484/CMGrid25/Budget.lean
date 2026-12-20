import Q484.Scales.Movement

namespace Q484.Scales
open Filter

/-- Lines 1247–1254. Choose sizes and probabilities before varying the complements. -/
theorem marked_node_budget {b d : ℕ} {j : ℕ → ℕ} {c a : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hc1 : c ≤ 1) (ha : 1 / (b : ℝ) ≤ a)
    (hj : ∀ᶠ t in atTop, j t < d)
    (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (supply : ∀ᶠ t in atTop,
      let y := window b t (j t)
      (∀ p ∈ pool t, p ≤ 2*y) ∧ c * y / Real.log y ≤ (pool t).card ∧
      16 * count b t (j t) ≤ (pool t).card) :
    ∃ (u : ℕ → ℕ) (x : ℕ → ℝ), ∀ᶠ t in atTop,
      let y := window b t (j t)
      let r := count b t (j t)
      8 * (r * u t) ≤ (pool t).card ∧
      (∀ p ∈ pool t, 1 / (2 * y : ℝ) ≤ 1 / (p : ℝ)) ∧
      0 ≤ x t ∧ x t ≤ 1 ∧ x t ≤ u t * (1 / (2 * y : ℝ)) ∧
      1 * (degree b t (j t) : ℝ) ^ (-a / 2) ≤ (x t / 2) ^ r := by
  classical
  have h : ∀ᶠ t in atTop, ∃ (k : ℕ) (z : ℝ),
      let y := window b t (j t)
      let r := count b t (j t)
      8 * (r * k) ≤ (pool t).card ∧
      (∀ p ∈ pool t, 1 / (2 * y : ℝ) ≤ 1 / (p : ℝ)) ∧
      0 ≤ z ∧ z ≤ 1 ∧ z ≤ k * (1 / (2 * y : ℝ)) ∧
      1 * (degree b t (j t) : ℝ) ^ (-a / 2) ≤ (z / 2) ^ r := by
    filter_upwards [moving_parameters hb hc hc1 ha hj, supply] with t hpar hs
    obtain ⟨k,z,hk,h0,h1,hx,hbudget⟩ := hpar (pool t).card hs.2.1 hs.2.2
    refine ⟨k,z,hk,?_,h0,h1,hx,by simpa only [one_mul] using hbudget⟩
    intro p hp
    have hprime : p.Prime := (inferInstance : Fact (⟨p,hp⟩ : ↥(pool t)).val.Prime).out
    apply one_div_le_one_div_of_le (by exact_mod_cast hprime.pos)
    exact_mod_cast hs.1 p hp
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  choose! u x hx using hN
  exact ⟨u,x,eventually_atTop.2 ⟨N,hx⟩⟩

end Q484.Scales
