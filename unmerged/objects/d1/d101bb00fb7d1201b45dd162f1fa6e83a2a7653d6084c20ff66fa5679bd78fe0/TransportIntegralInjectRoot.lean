import Q484.Crystal.PDInfinityRing

namespace Q484.Crystal
open Polynomial
variable {k : Type*} [CommRing k] [IsDomain k] (W : WeierstrassCurve.Affine k)
set_option maxHeartbeats 1400000

theorem transport_integral_infinity_cancel (a : pdInfinityRing W)
    (ha : AdjoinRoot.root (pdInfinityPolynomial W) * a = 0) : a = 0 := by
  let P := pdInfinityPolynomial W
  have hn : ¬ X ∣ P := by
    rintro ⟨g,hg⟩
    have e := congrArg (Polynomial.eval (0:k[X])) hg
    simp [P,pdInfinityPolynomial] at e
  induction a using AdjoinRoot.induction_on with
  | ih p =>
    change AdjoinRoot.mk P X * AdjoinRoot.mk P p = 0 at ha
    rw [← map_mul] at ha
    obtain ⟨q,hq⟩ := AdjoinRoot.mk_eq_zero.mp ha
    have h : X ∣ P*q := ⟨p,hq.symm⟩
    obtain ⟨r,rfl⟩ := (Polynomial.prime_X.dvd_or_dvd h).resolve_left hn
    apply AdjoinRoot.mk_eq_zero.mpr
    refine ⟨r,?_⟩
    apply mul_left_cancel₀ (X_ne_zero (R := k[X]))
    rw [hq]
    ring

theorem transport_integral_infinity_injective (S : Type*) [CommRing S] [Algebra (pdInfinityRing W) S]
    [IsLocalization.Away (AdjoinRoot.root (pdInfinityPolynomial W)) S] :
    Function.Injective (algebraMap (pdInfinityRing W) S) := by
  intro a b h
  obtain ⟨⟨_,n,rfl⟩,e⟩ := (IsLocalization.eq_iff_exists
    (.powers (AdjoinRoot.root (pdInfinityPolynomial W))) S).mp h
  change AdjoinRoot.root (pdInfinityPolynomial W)^n * a =
    AdjoinRoot.root (pdInfinityPolynomial W)^n * b at e
  induction n with
  | zero => simpa using e
  | succ n ih =>
    apply ih
    apply sub_eq_zero.mp
    apply transport_integral_infinity_cancel W
    rw [mul_sub,← mul_assoc,← mul_assoc,← pow_succ',e,sub_self]

end Q484.Crystal

