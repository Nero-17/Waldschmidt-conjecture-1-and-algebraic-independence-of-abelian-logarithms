import JZNSevenDomain
import JYNSevenRadius

open Filter Topology
namespace Q484.AddGauss

theorem jaaNSeven_multiple_ball {V L : Type*} [NormedAddCommGroup V]
    [IsUltrametricDist V] [CompleteSpace V] [NontriviallyNormedField L]
    [NormedSpace L V] (F : V → V → V) (p : ℕ) (C r : ℝ)
    (hC : 0 ≤ C) (hr : C * r < ‖(p : L)‖) (hp : ‖(p : L)‖ < 1)
    (h0 : F 0 0 = 0)
    (hF : ∀ a b x y, ‖a‖ ≤ r → ‖b‖ ≤ r → ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖(F a x - (a + x)) - (F b y - (b + y))‖ ≤
        C * max (max ‖a‖ ‖x‖) (max ‖b‖ ‖y‖) * max ‖a - b‖ ‖x - y‖) (hr0 : 0 < r) :
    ∃ g : V → V, (∀ x, ‖x‖ ≤ r →
      Tendsto (fun n : ℕ => ((p : L) ^ n)⁻¹ •
        (fun z => n7_recursive_multiple F z p)^[n] x) atTop (𝓝 (g x)) ∧
      g (n7_recursive_multiple F x p) = (p : L) • g x) ∧
      (∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖g x - g y‖ = ‖x - y‖) ∧
      g 0 = 0 ∧ Set.MapsTo g {x | ‖x‖ ≤ r} {x | ‖x‖ ≤ r} ∧
      ∀ h : V → V, ContinuousAt h 0 → h 0 = 0 →
        (∀ᶠ x in 𝓝 (0 : V), g (h x) = x) →
        ∃ s : ℝ, 0 < s ∧ s < r ∧
          ∀ x y, ‖x‖ ≤ s → ‖y‖ ≤ s → ‖h x - h y‖ = ‖x - y‖ := by
  obtain ⟨g,hg,hi,_⟩ := jzNSeven_multiple_limit (L := L) F p C r hC hr hp h0 hF
  have hz : ‖(0 : V)‖ ≤ r := by simpa using hr0.le
  have hzero (k : ℕ) : n7_recursive_multiple F 0 k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [n7_recursive_multiple, ih, h0]
  have gz : g 0 = 0 := by
    refine tendsto_nhds_unique (hg 0 hz).1 ?_
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    have he : (fun z => n7_recursive_multiple F z p)^[n] 0 = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih]; exact hzero p
    change (0 : V) = ((p : L) ^ n)⁻¹ • (fun z => n7_recursive_multiple F z p)^[n] 0
    rw [he, smul_zero]
  refine ⟨g,hg,hi,gz,?_,?_⟩
  · intro x hx
    have hn : ‖g x‖ = ‖x‖ := by simpa [gz] using hi x 0 hx hz
    exact hn.le.trans hx
  · intro h hc hh hu
    have hm : ∀ᶠ x in 𝓝 (0 : V), ‖h x‖ < r := by
      have ht := hc.tendsto
      rw [hh] at ht
      filter_upwards [ht (Metric.ball_mem_nhds (0 : V) hr0)] with x hx
      change h x ∈ Metric.ball (0 : V) r at hx
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    obtain ⟨a,ha,hs⟩ := Metric.mem_nhds_iff.mp (hm.and hu)
    refine ⟨min (a / 2) (r / 2), lt_min (half_pos ha) (half_pos hr0),
      (min_le_right _ _).trans_lt (half_lt_self hr0), ?_⟩
    have hb (x : V) (hx : ‖x‖ ≤ min (a / 2) (r / 2)) :
        ‖h x‖ < r ∧ g (h x) = x := by
      apply hs
      rw [Metric.mem_ball, dist_zero_right]
      exact (hx.trans (min_le_left _ _)).trans_lt (half_lt_self ha)
    intro x y hx hy
    have he := hi (h x) (h y) (hb x hx).1.le (hb y hy).1.le
    rw [(hb x hx).2, (hb y hy).2] at he
    exact he.symm

end Q484.AddGauss
