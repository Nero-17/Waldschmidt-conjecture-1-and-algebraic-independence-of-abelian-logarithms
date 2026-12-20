import Q484.HeightFull.SigmaDescent
import Q484.HeightFull.GalMatch

namespace Q484.Height.SigmaPeriods
open Q484.HeightGrid
variable {B C K L : Type} [AddCommGroup B] [AddCommGroup C]
  [Field K] [Field L] [Algebra K L] [Algebra L ℂ] (g : L ≃ₐ[K] L)
  {S A X Y ζ : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
  (d : SlopeDisc S A X Y ζ ⊤) (ι : B →+ C) (u : ℂ →+ C)
  (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
  (zeroes : ∀ z, S z = 0 ↔ u z = 0)
  (log : B → ℂ) (law : ∀ a, u (log a) = ι a)
  (inj : Function.Injective ι) (f : B →+ B) (mono : Function.Injective f)
  (coord : ∀ b, b ≠ 0 → GalMatch g (X (log b)) (X (log (f b))) ∧
    GalMatch g (Y (log b)) (Y (log (f b))) ∧ GalMatch g (deriv Y (log b)) (deriv Y (log (f b))))

include h d in
theorem difference_on (s t : ℂ) (hs : S s ≠ 0) (ht : S t ≠ 0) :
    S (s+t) * S (s-t) = (X t-X s)*(S s^2*S t^2) := by
  have e := d.diff s trivial t trivial
  rw [d.coord s trivial hs,d.coord t trivial ht] at e
  linear_combination e

include h d zeroes law inj in
theorem inverse_pair_value (a c : B) (ha : a ≠ 0) (hc : c ≠ 0)
    (hn : c ≠ a) (hp : c ≠ -a) :
    sigmaMultiply S (log a) (-(log a)) (log c) = -(X (log a) - X (log c))⁻¹ := by
  have sa : S (log a) ≠ 0 := mt (zeroes _).mp (by rw [law]; exact (map_ne_zero_iff ι inj).mpr ha)
  have sc : S (log c) ≠ 0 := mt (zeroes _).mp (by rw [law]; exact (map_ne_zero_iff ι inj).mpr hc)
  have h₁ : S (log c + log a) ≠ 0 := by
    rw [Ne,zeroes,map_add,law,law,← map_add,← map_zero ι,inj.eq_iff,add_eq_zero_iff_eq_neg]
    exact hp
  have h₂ : S (log c - log a) ≠ 0 := by
    rw [Ne,zeroes,map_sub,law,law,sub_eq_zero,inj.eq_iff]
    exact hn
  rw [h.opposite _ _ (fun t => d.odd t trivial) sa sc,sigmaLead,if_neg h₁,sigmaLead,if_neg h₂,
    h.difference_on d _ _ sc sa, mul_comm (S (log a) ^ 2),neg_div,
    ← one_div,← mul_div_mul_right 1 _ (mul_ne_zero (pow_ne_zero 2 sc) (pow_ne_zero 2 sa)),one_mul]

include h d zeroes law inj mono coord in
theorem double_match (a : B) (ha : a ≠ 0) :
    GalMatch g (sigmaLead S (2*log a) / S (log a)^4)
      (sigmaLead S (2*log (f a)) / S (log (f a))^4) := by
  classical
  have nonzero (b : B) (hb : b ≠ 0) : S (log b) ≠ 0 :=
    mt (zeroes _).mp (by rw [law]; exact (map_ne_zero_iff ι inj).mpr hb)
  have ratio (b : B) (hb : b ≠ 0) : sigmaLead S (2*log b) / S (log b)^4 =
      if b+b = 0 then -deriv Y (log b)/2 else -Y (log b) := by
    have hz := nonzero b hb
    have eq : S (2*log b) = 0 ↔ b+b = 0 := by
      rw [zeroes,two_mul,map_add,law,← map_add,← map_zero ι,inj.eq_iff]
    unfold sigmaLead
    by_cases e : b+b = 0
    · rw [if_pos (eq.mpr e),if_pos e]
      have he := h.sigma_double_zero (h.difference_on d) (fun z => d.dx z trivial)
        _ hz (d.dy _ trivial hz) (eq.mpr e)
      apply (div_eq_div_iff (pow_ne_zero 4 hz) two_ne_zero).mpr
      linear_combination he
    · rw [if_neg (mt eq.mp e),if_neg e,h.sigma_double (h.difference_on d) (fun z => d.dx z trivial) _ hz,
        mul_div_cancel_right₀ _ (pow_ne_zero 4 hz)]
  rw [ratio a ha,ratio (f a) ((map_ne_zero_iff f mono).mpr ha)]
  have eq : f a + f a = 0 ↔ a+a = 0 := by rw [← map_add]; exact map_eq_zero_iff f mono
  by_cases e : a+a = 0
  · rw [if_pos e,if_pos (eq.mpr e)]
    exact (coord a ha).2.2.neg.div (GalMatch.two g)
  · rw [if_neg e,if_neg (mt eq.mp e)]
    exact (coord a ha).2.1.neg

include h d zeroes law inj mono coord exactness in
theorem opposite_match (a b c : B) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a+b = 0) :
    GalMatch g (sigmaMultiply S (log a) (log b) (log c))
      (sigmaMultiply S (log (f a)) (log (f b)) (log (f c))) := by
  have opp (r t s : B) (e : r+t = 0) :
      sigmaMultiply S (log r) (log t) (log s) = sigmaMultiply S (log r) (-(log r)) (log s) := by
    have et : u (log t) = u (-(log r)) := by
      rw [map_neg,law,law,← map_neg,eq_neg_of_add_eq_zero_left ((add_comm _ _).trans e)]
    exact h.mult_replace u exactness rfl et rfl
  have rep (r t : B) (hr : r ≠ 0) (e : r+t = 0) :
      GalMatch g (sigmaMultiply S (log r) (log t) (log r))
        (sigmaMultiply S (log (f r)) (log (f t)) (log (f r))) := by
    have fr : f r ≠ 0 := (map_ne_zero_iff f mono).mpr hr
    have nz (s : B) (hs : s ≠ 0) : S (log s) ≠ 0 :=
      mt (zeroes _).mp (by rw [law]; exact (map_ne_zero_iff ι inj).mpr hs)
    rw [opp r t r e,opp (f r) (f t) (f r) (by rw [← map_add,e,map_zero]),
      h.repeated _ (fun z => d.odd z trivial) (nz _ hr),h.repeated _ (fun z => d.odd z trivial) (nz _ fr)]
    exact (h.double_match g d ι u zeroes log law inj f mono coord r hr).inv.neg
  by_cases ac : c = a
  · subst c
    exact rep a b ha hab
  by_cases bc : c = b
  · subst c
    rw [h.swap (log a) (log b),h.swap (log (f a)) (log (f b))]
    exact rep b a hb ((add_comm _ _).trans hab)
  have neg : c ≠ -a := by rwa [← eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hab)]
  rw [opp a b c hab,opp (f a) (f b) (f c) (by rw [← map_add,hab,map_zero]),
    h.inverse_pair_value d ι u zeroes log law inj a c ha hc ac neg,
    h.inverse_pair_value d ι u zeroes log law inj (f a) (f c) ((map_ne_zero_iff f mono).mpr ha)
      ((map_ne_zero_iff f mono).mpr hc) (fun he => ac (mono he))
      (by rw [← map_neg]; exact fun he => neg (mono he))]
  exact ((coord a ha).1.sub (coord c hc).1).inv.neg

end Q484.Height.SigmaPeriods


