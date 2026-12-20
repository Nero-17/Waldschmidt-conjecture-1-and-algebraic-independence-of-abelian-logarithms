import Q484.HeightFull.HJetComplex
namespace Q484.HeightGrid
open Filter Topology
variable {X Y ζ : ℂ → ℂ} {z g : ℂ}
set_option maxHeartbeats 1000000
theorem SlopeDisc.dy_cubic {S A : ℂ → ℂ} (d : SlopeDisc S A X Y ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    {g₃ : ℂ} (curve : ∀ w, S w ≠ 0 → Y w ^ 2 = 4 * X w ^ 3 - g * X w - g₃)
    (hs : S z ≠ 0) : HasDerivAt Y (6 * (X z * X z) - g / 2) z := by
  have hne : ∀ᶠ w in 𝓝 z, S w ≠ 0 := (d.ds z trivial hs).continuousAt.eventually_ne hs
  have hy : AnalyticAt ℂ Y z := by
    obtain ⟨U,hU,ho,hzU⟩ := mem_nhds_iff.mp hne
    exact DifferentiableOn.analyticAt (fun w hw =>
      (d.dy w trivial (hU hw)).differentiableWithinAt) (ho.mem_nhds hzU)
  have hh : ∀ᶠ w in 𝓝[≠] z, S (w+w) ≠ 0 := by
    by_cases h : S (z+z) = 0
    · have h' := (simple _ h)
      have ds := differentiableAt_of_deriv_ne_zero h'
      have hc : HasDerivAt (fun w : ℂ => w+w) (1+1) z :=
        (hasDerivAt_id' z).add (hasDerivAt_id' z)
      have he : HasDerivAt (fun w => S (w+w)) (deriv S (z+z) * (1+1)) z := by
        apply HasDerivAt.comp (h := fun w : ℂ => w+w) z ds.hasDerivAt hc
      exact he.eventually_ne (mul_ne_zero h' (by norm_num))
    · have hc : ContinuousAt (fun w : ℂ => S (w+w)) z :=
        ContinuousAt.comp (f := fun w : ℂ => w+w) (d.ds _ trivial h).continuousAt
          (continuousAt_id.add continuousAt_id)
      exact (hc.eventually_ne h).filter_mono nhdsWithin_le_nhds
  have eq : deriv Y =ᶠ[𝓝[≠] z] fun w => 6 * (X w * X w) - g / 2 := by
    filter_upwards [hh,hne.filter_mono nhdsWithin_le_nhds] with w hww hw
    have ny := (Q484.Height.sigmaChord_tangent d simple w w hw hw hww rfl).1
    have dx := d.dx w trivial hw
    have hrel : (fun u => Y u ^ 2) =ᶠ[𝓝 w] fun u => 4 * X u ^ 3 - g * X u - g₃ :=
      ((d.ds w trivial hw).continuousAt.eventually_ne hw).mono curve
    have dy := (d.dy w trivial hw).hasDerivAt
    have h := (dy.pow 2).unique
      (((((dx.pow 3).const_mul 4).sub (dx.const_mul g)).sub_const g₃).congr_of_eventuallyEq hrel)
    apply mul_left_cancel₀ (mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) ny)
    push_cast at h
    linear_combination h
  have hx := (d.dx z trivial hs).continuousAt
  have ht : ContinuousAt (fun w => 6 * (X w * X w) - g / 2) z :=
    (continuousAt_const.mul (hx.mul hx)).sub continuousAt_const
  have hval := tendsto_nhds_unique (hy.deriv.continuousAt.continuousWithinAt
    (s := {z}ᶜ)) (ht.continuousWithinAt.tendsto.congr' eq.symm)
  exact hval ▸ (d.dy z trivial hs).hasDerivAt

#print axioms SlopeDisc.dy_cubic
#print axioms kernel_logFibre_sum
end Q484.HeightGrid
