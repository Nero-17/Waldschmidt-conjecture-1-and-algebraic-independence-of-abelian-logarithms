import Q484.Crystal.TracePeriodPrimitive
namespace Q484.JointCrystal
open Q484.Crystal Filter
open scoped PeriodPair Topology Classical

theorem chainSigmaRegular (p : PeriodPair) (r : ℝ) (s : Finset p.lattice)
    (hs : ∀ w : p.lattice, ‖w.val‖ < r → w ∈ s) :
    DifferentiableOn ℂ (fun z => ∑' w : p.lattice,
      if w ∈ s then 0 else -traceNegativeZetaTerm w.val z) (Metric.ball 0 r) := by
  let g := fun w : p.lattice => fun z : ℂ =>
    if w ∈ s then 0 else -traceNegativeZetaTerm w.val z
  have hu : HasSumLocallyUniformly g (fun z => ∑' w, g w z) := by
    refine p.hasSumLocallyUniformly_aux (u := fun R w => 2*R^2*‖w‖^(-3 : ℝ)) _
      (fun _ _ => (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun R hR =>
      Filter.eventually_atTop.mpr ⟨2*R,?_⟩
    rintro _ h z hz l rfl
    dsimp [g]
    split_ifs
    · rw [norm_zero]; positivity
    rw [norm_neg]
    exact trace_negative_zeta_bound R hR z hz l.val h
  refine hu.hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun t => .fun_sum fun w _ => ?_) Metric.isOpen_ball
  intro z hz
  by_cases hw : w ∈ s
  · simp only [g,if_pos hw]
    exact differentiableWithinAt_const _
  have ne : z ≠ w.val := by
    rintro rfl
    exact hw (hs w (by simpa using hz))
  simpa only [g,if_neg hw] using
    (trace_negative_zeta_deriv w.val z ne).neg.differentiableAt.differentiableWithinAt
      (s := Metric.ball 0 r)

#print axioms chainSigmaRegular
end Q484.JointCrystal
