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
  rw [he,tsum_add ((hsum.hasSum (x := z)).summable) (summable_ite_eq _ _),tsum_ite_eq]
  unfold traceNegativeZetaTerm
  ring
#print axioms threeGridZetaPoleN6
end Q484.ChartPhysical
