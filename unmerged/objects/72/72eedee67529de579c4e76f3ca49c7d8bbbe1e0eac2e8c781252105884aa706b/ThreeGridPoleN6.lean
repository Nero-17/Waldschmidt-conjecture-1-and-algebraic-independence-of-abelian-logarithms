import Q484.Crystal.TracePeriodPrimitive
import Q484.Crystal.TracePeriodPair
namespace Q484.ChartPhysical
open Q484.Crystal Filter
open scoped PeriodPair Topology
set_option maxHeartbeats 1800000
theorem threeGridZetaPoleN6 (L : PeriodPair) (a : L.lattice) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f a.val ∧
      ∀ z : ℂ, tracePeriodZeta L z = (z - a.val)⁻¹ + f z := by
  classical
  let p := fun (w : L.lattice) (z : ℂ) => if w = a then (0 : ℂ) else traceNegativeZetaTerm w.val z
  have hsum : HasSumLocallyUniformly p (fun z => ∑' w, p w z) := by
    refine L.hasSumLocallyUniformly_aux (u := fun r w => 2*r^2*‖w‖^(-3 : ℝ)) _
      (fun _ _ => (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr =>
      Filter.eventually_atTop.mpr ⟨2*r,?_⟩
    rintro _ h z hz l rfl
    unfold p
    split
    · rw [norm_zero]; positivity
    · exact trace_negative_zeta_bound r hr z hz l.val h
  obtain ⟨U,hU,ho,ha⟩ := mem_nhds_iff.mp (L.compl_lattice_sdiff_singleton_mem_nhds a.val)
  have hdiff : DifferentiableOn ℂ (fun z => ∑' w, p w z) U := by
    refine hsum.tendstoLocallyUniformlyOn.differentiableOn ?_ ho
    filter_upwards with s
    apply DifferentiableOn.fun_sum
    intro w _
    by_cases h : w = a
    · simp [p,h,differentiableOn_const]
    · intro z hz
      have hn : z ≠ w.val := by
        rintro rfl
        exact hU hz ⟨w.property, fun e => h (Subtype.ext e)⟩
      simp only [p,if_neg h]
      exact (trace_negative_zeta_deriv w.val z hn).differentiableAt.differentiableWithinAt
  have han := hdiff.analyticAt (ho.mem_nhds ha)
  refine ⟨fun z => a.val⁻¹ + z / a.val^2 - ∑' w, p w z, by fun_prop, ?_⟩
  intro z
  have he : (fun w : L.lattice => traceNegativeZetaTerm w.val z) =
      fun w => p w z + if w = a then traceNegativeZetaTerm a.val z else 0 := by
    funext w
    by_cases hw : w = a <;> simp [p,hw]
  unfold tracePeriodZeta
  rw [he,Summable.tsum_add (show Summable (fun w => p w z) from hsum.hasSum.summable) (summable_of_ne_finset_zero (s := {a}) (by intro w hw; simp_all only [Finset.mem_singleton,if_neg,not_false_eq_true])),tsum_ite_eq]
  unfold traceNegativeZetaTerm
  ring
#print axioms threeGridZetaPoleN6
theorem threeGridPoleN6 (L : PeriodPair) (a : L.lattice) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f a.val ∧ ∀ᶠ z in 𝓝 a.val, z ≠ a.val →
      tracePeriodZeta L z = (z - a.val)⁻¹ + f z ∧
      ℘[L] z = 1 / (z - a.val)^2 - deriv f z ∧
      ℘'[L] z = -2 / (z - a.val)^3 - deriv (deriv f) z := by
  obtain ⟨f,hf,he⟩ := threeGridZetaPoleN6 L a
  have hp : ∀ᶠ z in 𝓝 a.val, z ≠ a.val → ℘[L] z = 1 / (z - a.val)^2 - deriv f z := by
    filter_upwards [hf.eventually_analyticAt,L.compl_lattice_sdiff_singleton_mem_nhds a.val] with z hz hu
    intro hn
    have hl : z ∉ L.lattice := fun h => hu ⟨h,hn⟩
    have h := trace_period_zeta_deriv L z hl
    rw [funext he] at h
    have h' := (((hasDerivAt_id' z).sub_const a.val).inv (sub_ne_zero.mpr hn)).add hz.differentiableAt.hasDerivAt
    have eq := h.unique h'
    rw [neg_div] at eq
    linear_combination -eq
  refine ⟨f,hf,?_⟩
  filter_upwards [hp.eventually_nhds,hf.deriv.eventually_analyticAt,
    L.compl_lattice_sdiff_singleton_mem_nhds a.val] with z hz hd hu
  intro hn
  have hl : z ∉ L.lattice := fun h => hu ⟨h,hn⟩
  have hh : ℘[L] =ᶠ[𝓝 z] fun y => 1 / (y - a.val)^2 - deriv f y := by
    filter_upwards [hz,eventually_ne_nhds hn] with y hy ne using hy ne
  refine ⟨he z,hh.eq_of_nhds,?_⟩
  have h := (trace_period_dx L z hl).congr_of_eventuallyEq hh.symm
  have nz := sub_ne_zero.mpr hn
  have h' := ((hasDerivAt_const z (1 : ℂ)).div (((hasDerivAt_id' z).sub_const a.val).pow 2)
    (pow_ne_zero 2 nz)).sub hd.differentiableAt.hasDerivAt
  rw [h.unique h']
  simp only [Pi.pow_apply, Pi.sub_apply, id_eq, Pi.ofNat_apply, Pi.one_apply]
  field_simp
  ring
#print axioms threeGridPoleN6
end Q484.ChartPhysical


