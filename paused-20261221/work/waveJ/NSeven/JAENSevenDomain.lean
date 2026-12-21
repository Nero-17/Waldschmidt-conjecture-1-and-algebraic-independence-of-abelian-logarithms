import JADNSevenDomain
open Filter Topology
namespace Q484.AddGauss

theorem jaeNSeven_common_chart_ball {V I T : Type*} [Finite I]
    [NormedAddCommGroup V] [IsUltrametricDist V]
    (F : V → V → V) (g e : V → V) (r : ℝ) (hr : 0 < r)
    (closed : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x y‖ ≤ r)
    (hg : g 0 = 0) (law : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → g (F x y) = g x + g y)
    (iso : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖g x - g y‖ = ‖x - y‖)
    (he : ContinuousAt e 0) (left : ∀ᶠ x in 𝓝 (0 : V), e (g x) = x)
    (right : ∀ᶠ x in 𝓝 (0 : V), g (e x) = x)
    (eligible : I → T → Prop) (inChart : I → T → V → Prop)
    (near : ∀ i, ∀ᶠ z in 𝓝 (0 : V), ∀ P, eligible i P → inChart i P z) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧ ∀ t : ℝ, t ≤ s →
      Set.BijOn g {x | ‖x‖ ≤ t} {x | ‖x‖ ≤ t} ∧
      Set.BijOn e {x | ‖x‖ ≤ t} {x | ‖x‖ ≤ t} ∧
      (∀ i P, eligible i P → ∀ x, ‖x‖ ≤ t → inChart i P (e x)) ∧
      (∀ x y, ‖x‖ ≤ t → ‖y‖ ≤ t → e (x+y) = F (e x) (e y)) := by
  have hall : ∀ᶠ z in 𝓝 (0 : V), ∀ i P, eligible i P → inChart i P z :=
    Filter.eventually_all.mpr near
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hall
  obtain ⟨s,hs,hsr,hsδ,H⟩ :=
    jadNSeven_subball F g e r hr closed hg law iso he left right δ hδ
  refine ⟨s,hs,hsr,?_⟩
  intro t ht
  obtain ⟨gg,ee,_,hadd⟩ := H t ht
  refine ⟨gg,ee,?_,hadd⟩
  intro i P hp x hx
  have hext : ‖e x‖ ≤ t := ee.1 hx
  have hb : e x ∈ Metric.ball (0 : V) δ := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (hext.trans ht).trans_lt hsδ
  exact hsub hb i P hp

end Q484.AddGauss
