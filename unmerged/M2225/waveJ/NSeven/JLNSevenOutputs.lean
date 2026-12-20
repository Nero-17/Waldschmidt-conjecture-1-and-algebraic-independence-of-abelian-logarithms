import JKOutputs

open Filter Topology
namespace Q484.AddGauss

theorem n7_exp_of_log_limits {V G : Type*}
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V]
    [AddCommGroup G] [TopologicalSpace G] [ContinuousAdd G]
    (l : OpenPartialHomeomorph G V) (hl : (0 : G) ∈ l.source)
    (a : ℕ → G → V) (ha : ∀ n, a n 0 = 0)
    (lim : ∀ᶠ x in 𝓝 (0 : G), Tendsto (fun n => a n x) atTop (𝓝 (l x)))
    (err : ∀ᶠ z in 𝓝 (0 : G × G), Tendsto
      (fun n => a n (z.1 + z.2) - (a n z.1 + a n z.2)) atTop (𝓝 0))
    (e : V → G) (inv : ∀ᶠ x in 𝓝 (0 : V), e x ∈ l.source ∧ l (e x) = x) :
    e =ᶠ[𝓝 0] l.symm ∧ ContinuousAt e 0 ∧ e 0 = 0 ∧
    ∀ᶠ z in 𝓝 (0 : V × V), e (z.1 + z.2) = e z.1 + e z.2 := by
  have hz : l 0 = 0 := tendsto_nhds_unique lim.self_of_nhds
    (by simpa only [ha] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : V)) atTop (𝓝 0)))
  have add : ∀ᶠ z in 𝓝 (0 : G × G), l (z.1 + z.2) = l z.1 + l z.2 := by
    have s : Tendsto (fun z : G × G => z.1 + z.2) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun z : G × G => z.1 + z.2) := by fun_prop
      simpa only [Prod.fst_zero, Prod.snd_zero, zero_add] using hc.tendsto 0
    filter_upwards [err, s.eventually lim,
      (continuous_fst.tendsto (0 : G × G)).eventually lim,
      (continuous_snd.tendsto (0 : G × G)).eventually lim] with z h hsum h1 h2
    exact sub_eq_zero.mp (tendsto_nhds_unique (hsum.sub (h1.add h2)) h)
  obtain ⟨hc,h0,hadd⟩ := n7_exp_from_local_log l hl hz add
  have eq : e =ᶠ[𝓝 0] l.symm := by
    filter_upwards [inv] with x hx
    exact (l.left_inv hx.1).symm.trans (congrArg l.symm hx.2)
  refine ⟨eq,hc.congr eq.symm,eq.eq_of_nhds.trans h0,?_⟩
  have s : Tendsto (fun z : V × V => z.1 + z.2) (𝓝 0) (𝓝 0) := by
    have hc' : Continuous (fun z : V × V => z.1 + z.2) := by fun_prop
    simpa only [Prod.fst_zero, Prod.snd_zero, zero_add] using hc'.tendsto 0
  filter_upwards [hadd, s.eventually eq,
    (continuous_fst.tendsto (0 : V × V)).eventually eq,
    (continuous_snd.tendsto (0 : V × V)).eventually eq] with z h hs h1 h2
  exact hs.trans (h.trans (congrArg₂ (· + ·) h1 h2).symm)

end Q484.AddGauss
