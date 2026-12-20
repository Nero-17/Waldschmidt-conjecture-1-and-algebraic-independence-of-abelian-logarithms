import Q484.Height.BernardiEntire
import Q484.HeightFull.VectorSigmaDifference

namespace Q484.Height
open Q484.HeightFull Q484.HeightGrid Filter Topology

/- Differentiating the cleared Fay identity avoids division at lattice points. -/
set_option maxHeartbeats 900000 in
theorem rankAnalyticAddition (S A : ℂ → ℂ) (hs : Differentiable ℂ S)
    (odd : ∀ z, S (-z) = -S z) (one : deriv S 0 = 1)
    (diff : ∀ z v, S (z+v)*S (z-v) = S z^2*A v - A z*S v^2)
    (u v q : ℂ) : BernardiEntireIdentity S (deriv S) u v q := by
  have zero : S 0 = 0 := by
    have h := odd 0
    rw [neg_zero] at h
    linear_combination h / 2
  have h₀ : HasDerivAt S 1 0 := one ▸ (hs 0).hasDerivAt
  have plus (a : ℂ) : HasDerivAt (fun t => S (a+t)) (deriv S a) 0 := by
    have h : HasDerivAt S (deriv S a) (a+0) := by simpa using (hs a).hasDerivAt
    simpa [Function.comp_def] using h.comp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).const_add a)
  have minus : HasDerivAt (fun t => S (q-t)) (-(deriv S q)) 0 := by
    have h : HasDerivAt S (deriv S q) (q-0) := by simpa using (hs q).hasDerivAt
    simpa [Function.comp_def] using h.comp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).const_sub q)
  have lhs := (((plus (u+v+q)).mul minus).const_mul (S u*S v)).add
    (((plus (u+v)).mul h₀).mul_const (S (u+q)*S (v+q)))
  have rhs := ((plus u).mul (plus v)).const_mul (S (u+v+q)*S q)
  have H := lhs.unique (rhs.congr_of_eventuallyEq (Eventually.of_forall fun t =>
    sigma_fay S A ⊤ (fun x _ y _ => diff x y) (fun x _ => odd x) u v q t
      (by trivial) (by trivial) (by trivial) (by trivial)))
  simp only [add_zero,sub_zero,zero,mul_zero,zero_add,mul_one] at H
  unfold BernardiEntireIdentity
  linear_combination H

theorem rankAnalyticAdditionPeriods {S : ℂ → ℂ} {periods quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S periods quasi) (L : PeriodPair) (odd : ∀ z, S (-z) = -S z)
    (zeros : ∀ z, S z = 0 ↔ z ∈ L.lattice)
    (lat : ∀ z ∈ L.lattice, ∃ a, periods a = z)
    (u v q : ℂ) : BernardiEntireIdentity S (deriv S) u v q := by
  obtain ⟨A,d⟩ := vectorSigmaClassical h L odd zeros lat
  exact rankAnalyticAddition S A h.diff odd h.one
    (fun z v => d.diff z (by trivial) v (by trivial)) u v q

#print axioms rankAnalyticAdditionPeriods
end Q484.Height

