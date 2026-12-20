import Q484.HeightFull.RankAnalyticLattice
import Q484.HeightFull.RankAnalyticTwist

namespace Q484.Height
open Q484.HeightFull Q484.HeightGrid Filter Topology

set_option maxHeartbeats 1200000 in
theorem rankSigmaOffset {S A X : ℂ → ℂ}
    (hs : Differentiable ℂ S) (zero : S 0 = 0) (unit : deriv S 0 = 1)
    (diff : ∀ z t, S (z+t)*S (z-t) = S z^2*A t - A z*S t^2)
    (coord : ∀ z, S z ≠ 0 → A z = X z*S z^2) :
    ∃ c : ℂ, ∀ z, S z ≠ 0 →
      HasDerivAt (fun u => deriv S u / S u) (-X z - c) z := by
  have plus (f : ℂ → ℂ) (hf : Differentiable ℂ f) (z t : ℂ) :
      HasDerivAt (fun x => f (z+x)) (deriv f (z+t)) t := by
    simpa [Function.comp_def] using (hf (z+t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_add z)
  have minus (f : ℂ → ℂ) (hf : Differentiable ℂ f) (z t : ℂ) :
      HasDerivAt (fun x => f (z-x)) (-deriv f (z-t)) t := by
    simpa [Function.comp_def] using (hf (z-t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_sub z)
  obtain ⟨w,hw⟩ : ∃ w, S w ≠ 0 := by
    by_contra! he
    rw [show S = fun _ => 0 from funext he,deriv_const'] at unit
    exact zero_ne_one unit
  have ha : Differentiable ℂ A := by
    have eq : A = fun t => (S (w+t)*S (w-t) + A w*S t^2) / S w^2 := by
      funext t
      rw [diff,sub_add_cancel,mul_div_cancel_left₀ _ (pow_ne_zero 2 hw)]
    rw [eq]
    exact fun t => ((((plus S hs w t).mul (minus S hs w t)).add
      (((hs t).hasDerivAt.pow 2).const_mul (A w))).div_const _).differentiableAt
  have hds : Differentiable ℂ (deriv S) := fun t =>
    (hs.analyticAt t).deriv.differentiableAt
  have hda : Differentiable ℂ (deriv A) := fun t =>
    (ha.analyticAt t).deriv.differentiableAt
  refine ⟨-deriv (deriv A) 0 / 2,?_⟩
  intro z hz
  have first (t : ℂ) : deriv S (z+t)*S (z-t) + S (z+t)*(-deriv S (z-t)) =
      S z^2*deriv A t - A z*(deriv S t*S t + S t*deriv S t) := by
    refine ((plus S hs z t).mul (minus S hs z t)).unique
      ((((ha t).hasDerivAt.const_mul (S z^2)).sub
        (((hs t).hasDerivAt.mul (hs t).hasDerivAt).const_mul (A z))).congr_of_eventuallyEq ?_)
    exact Eventually.of_forall fun x => by simpa only [Pi.mul_apply,Pi.sub_apply,pow_two] using diff z x
  have lhs := ((plus _ hds z 0).mul (minus S hs z 0)).add
    ((plus S hs z 0).mul (minus _ hds z 0).neg)
  have rhs := ((hda 0).hasDerivAt.const_mul (S z^2)).sub
    ((((hds 0).hasDerivAt.mul (hs 0).hasDerivAt).add
      ((hs 0).hasDerivAt.mul (hds 0).hasDerivAt)).const_mul (A z))
  have e := lhs.unique (rhs.congr_of_eventuallyEq (Eventually.of_forall first))
  simp only [Pi.neg_apply,add_zero,sub_zero,zero,unit,coord z hz] at e
  convert (hds z).hasDerivAt.div (hs z).hasDerivAt hz using 1
  rw [eq_div_iff (pow_ne_zero 2 hz)]
  linear_combination -e / 2

#print axioms rankSigmaOffset
end Q484.Height


