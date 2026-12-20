import Q484.Crystal.TracePeriodPrimitive
namespace Q484.Height.FW
open Q484.Crystal Filter Metric
open scoped Topology
set_option maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency true

def ChainSigmaDisk (p : PeriodPair) (r : ℝ) (S : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ S (ball 0 r) ∧ deriv S 0 = 1 ∧
  (∀ z ∈ ball (0:ℂ) r, S z = 0 ↔ z ∈ p.lattice) ∧
  ∀ z ∈ ball (0:ℂ) r, z ∉ p.lattice → deriv S z = tracePeriodZeta p z * S z

theorem chainSigmaDiskUnique {p : PeriodPair} {r s : ℝ} {S T : ℂ → ℂ}
    (hr : 0 < r) (hrs : r ≤ s) (u : ChainSigmaDisk p r S) (v : ChainSigmaDisk p s T) :
    Set.EqOn S T (ball 0 r) := by
  have sub : ball (0:ℂ) r ⊆ ball 0 s := ball_subset_ball hrs
  have an := u.1.analyticOnNhd isOpen_ball
  have bn := (v.1.mono sub).analyticOnNhd isOpen_ball
  have h0 : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self hr
  have sz := (u.2.2.1 _ h0).mpr p.lattice.zero_mem
  have tz := (v.2.2.1 _ (sub h0)).mpr p.lattice.zero_mem
  let F := fun z => dslope S 0 z / dslope T 0 z
  have f0 : F 0 = 1 := by simp [F,dslope,u.2.1,v.2.1]
  have af : AnalyticAt ℂ F 0 :=
    ((an 0 h0).dslope 0).div ((bn 0 h0).dslope 0) (by simp [dslope,v.2.1])
  have same (z : ℂ) (hz : z ≠ 0) : F z = S z / T z := by
    simp [F,dslope,hz,slope_def_module,sz,tz,smul_eq_mul]
    <;> field_simp
  have loc : ∀ᶠ z in 𝓝[≠] (0:ℂ), deriv F z = 0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr),
      mem_nhdsWithin_of_mem_nhds (p.compl_lattice_sdiff_singleton_mem_nhds 0)] with z hz hz' hl
    have hn : z ∉ p.lattice := fun hm => hl ⟨hm,hz⟩
    have ne := mt (v.2.2.1 z (sub hz')).mp hn
    have eq : F =ᶠ[𝓝 z] fun t => S t / T t := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (show z ∈ ({0} : Set ℂ)ᶜ from hz)] with t ht
      exact same t ht
    rw [eq.deriv_eq, ((an z hz').differentiableAt.hasDerivAt.div
      (bn z hz').differentiableAt.hasDerivAt ne).deriv,
      u.2.2.2 z hz' hn, v.2.2.2 z (sub hz') hn]
    ring
  have d0 : deriv F 0 = 0 := tendsto_nhds_unique_of_eventuallyEq
    af.deriv.continuousAt.continuousWithinAt tendsto_const_nhds loc
  have near : ∀ᶠ z in 𝓝 (0:ℂ), deriv F z = 0 := by
    exact eventually_nhdsWithin_iff.mp loc |>.mono fun z hz => by
      by_cases e : z = 0
      · exact e.symm ▸ d0
      · exact hz e
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (near.and af.eventually_analyticAt)
  have val : ∀ᶠ z in 𝓝 (0:ℂ), S z = T z := by
    filter_upwards [ball_mem_nhds _ hε, ball_mem_nhds _ hr,
      p.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz hzr hl
    by_cases e : z = 0
    · rw [e,sz,tz]
    have hn : z ∉ p.lattice := fun hm => hl ⟨hm,e⟩
    have heq : F z = F 0 := isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball (0:ℂ) ε).isPreconnected
      (fun w hw => (he hw).2.differentiableAt.differentiableWithinAt)
      (fun {w} hw => (he hw).1) hz (mem_ball_self hε)
    rw [same z e,f0] at heq
    exact (div_eq_one_iff_eq (mt (v.2.2.1 z (sub hzr)).mp hn)).mp heq
  exact an.eqOn_of_preconnected_of_eventuallyEq bn (convex_ball (0:ℂ) r).isPreconnected h0 val

#print axioms chainSigmaDiskUnique
end Q484.Height.FW
