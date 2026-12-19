import Mathlib

namespace Q484.Signed
open Filter Topology

theorem short_perturb_add {K : Type*} [NontriviallyNormedField K] [CharZero K]
    {G : Type*} [AddCommGroup G] (e : K → G) (zero : e 0 = 0)
    (h : ∀ᶠ z : K × K in 𝓝 0, z.1 ≠ 0 → z.2 ≠ 0 → z.1 ≠ z.2 →
      z.1 + z.2 ≠ 0 → e (z.1 + z.2) = e z.1 + e z.2) :
    ∀ᶠ z : K × K in 𝓝 0, e (z.1 + z.2) = e z.1 + e z.2 := by
  have avoid (x y : K) : ∀ᶠ r : K in 𝓝[≠] 0, x ≠ y + r := by
    have hn : ∀ᶠ r : K in 𝓝[≠] 0, r ≠ x - y := by
      by_cases he : x - y = 0
      · rw [he]
        exact self_mem_nhdsWithin
      exact (eventually_ne_nhds (Ne.symm he)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hn] with r hr
    intro he
    apply hr
    rw [he, add_sub_cancel_left]
  have shift (x y : K)
      (law : ∀ᶠ z : K × K in 𝓝 (x,y), z.1 ≠ 0 → z.2 ≠ 0 → z.1 ≠ z.2 →
        z.1 + z.2 ≠ 0 → e (z.1 + z.2) = e z.1 + e z.2) :
      ∀ᶠ r : K in 𝓝[≠] 0, e (x + (y + r)) = e x + e (y + r) := by
    by_cases hx : x = 0
    · exact Eventually.of_forall fun r => by rw [hx, zero_add, zero, zero_add]
    have ht : Tendsto (fun r : K => (x,y+r)) (𝓝 0) (𝓝 (x,y)) := by
      have hc : Continuous (fun r : K => (x,y+r)) := by fun_prop
      simpa only [add_zero] using hc.tendsto (0 : K)
    filter_upwards [(ht.eventually law).filter_mono nhdsWithin_le_nhds,
      avoid 0 y, avoid x y, avoid (-x) y] with r hr hn hd hs
    exact hr hx (Ne.symm hn) hd (fun he => hs (neg_eq_iff_add_eq_zero.mpr he))
  have fst : Tendsto (@Prod.fst K K) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  have snd : Tendsto (@Prod.snd K K) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
  have sum : Tendsto (fun z : K × K => z.1 + z.2) (𝓝 0) (𝓝 0) := by
    simpa only [zero_add] using fst.add snd
  have hy : Tendsto (fun z : K × K => (z.2, (0:K))) (𝓝 0) (𝓝 0) :=
    snd.prodMk_nhds tendsto_const_nhds
  have hs : Tendsto (fun z : K × K => (z.1 + z.2, (0:K))) (𝓝 0) (𝓝 0) :=
    sum.prodMk_nhds tendsto_const_nhds
  have stable := eventually_eventually_nhds.mpr h
  filter_upwards [stable, hy.eventually stable, hs.eventually stable] with z hxy hy₀ hs₀
  obtain ⟨r,hr,hy',hs'⟩ := ((shift z.1 z.2 hxy).and
    ((shift z.2 0 hy₀).and (shift (z.1 + z.2) 0 hs₀))).exists
  simp only [zero_add] at hy' hs'
  exact add_right_cancel (show e (z.1 + z.2) + e r = (e z.1 + e z.2) + e r by
    rw [← hs', add_assoc, hr, hy', add_assoc])

#print axioms short_perturb_add
end Q484.Signed
