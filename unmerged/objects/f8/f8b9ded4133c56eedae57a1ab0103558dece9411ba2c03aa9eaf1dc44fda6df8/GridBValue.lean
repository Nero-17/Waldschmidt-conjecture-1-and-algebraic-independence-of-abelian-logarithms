import Q484.HeightFull.SigmaPoint
import Q484.HeightFull.SigmaChord
import Q484.HeightFull.DivisionDistributionSigma

namespace Q484.Height.SigmaPeriods
open Q484.HeightGrid WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    (W : WeierstrassCurve.Affine K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {S A X Y ζ : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (d : SlopeDisc S A X Y ζ ⊤)
    (u : ℂ →+ Point ((W.baseChange L).baseChange ℂ))
    (aff : ∀ t, S t ≠ 0 → ∃ he, u t = Point.some (X t) (Y t/2) he)
    (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
    (zeroes : ∀ z, S z = 0 ↔ u z = 0)
    (inj : Function.Injective Λ)

include h₁ h₂ h₃ h d aff exactness zeroes inj in
theorem gridZetaMultiple (Q : Point (W.baseChange L)) (z : ℂ)
    (eqQ : u z = complexPointEmbedding W L Q) (hz : S z ≠ 0) (n : ℕ) :
    ∃ c : L, algebraMap L ℂ c = extendedZeta S Λ quasi (n*z) - n*ζ z := by
  have reg (w : ℂ) (hw : S w ≠ 0) : extendedZeta S Λ quasi w = ζ w := by
    rw [extendedZeta,ite_eq_right hw,(d.ds w trivial hw).deriv,mul_div_cancel_right₀ _ hw]
  have per := h.extendedZeta_period u exactness zeroes inj
  have atPeriod (a : ℤ × ℤ) : extendedZeta S Λ quasi (Λ a) = quasi a := by
    simpa only [zero_add,h.extendedZeta_zero inj] using per 0 a
  have neg : extendedZeta S Λ quasi (-z) = -ζ z := by
    have hn : S (-z) ≠ 0 := by rw [d.odd z trivial]; exact neg_ne_zero.mpr hz
    have e := ((d.ds (-z) trivial hn).comp z (hasDerivAt_id' z).neg).unique
      ((d.ds z trivial hz).neg.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => d.odd w trivial))
    rw [reg _ hn]
    rw [d.odd z trivial] at e
    apply mul_right_cancel₀ hz
    linear_combination e
  induction n with
  | zero => exact ⟨0,by simp [h.extendedZeta_zero inj]⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    rw [Nat.cast_succ,add_mul,one_mul]
    have step : ∃ l : L, algebraMap L ℂ l =
        extendedZeta S Λ quasi (n*z+z) - extendedZeta S Λ quasi (n*z) - ζ z := by
      by_cases hw : S (n*z) = 0
      · obtain ⟨a,ha⟩ := (exactness _).mp ((zeroes _).mp hw)
        refine ⟨0,?_⟩
        rw [map_zero,← ha,add_comm (Λ a),per,atPeriod,reg _ hz]
        ring
      by_cases hs : S (n*z+z) = 0
      · obtain ⟨a,ha⟩ := (exactness _).mp ((zeroes _).mp hs)
        have e : (n:ℂ)*z = -z+Λ a := by rw [ha]; ring
        refine ⟨0,?_⟩
        rw [map_zero,← ha,e,per,neg,atPeriod]
        ring
      rw [reg _ hs,reg _ hw]
      have eqn : u (n*z) = complexPointEmbedding W L (n • Q) := by
        rw [← nsmul_eq_mul,map_nsmul,eqQ,map_nsmul]
      exact sigmaChord_algebraic L d h.simple _ _ hw hz hs
        (affine_coord W h₁ h₂ h₃ h d u aff _ _ eqn hw)
        (affine_coord W h₁ h₂ h₃ h d u aff _ _ eqQ hz)
    obtain ⟨l,hl⟩ := step
    refine ⟨c+l,?_⟩
    rw [map_add,hc,hl]
    ring

include h₁ h₂ h₃ h d aff exactness zeroes inj in
theorem gridBValue (Q P : Point (W.baseChange L)) (z t q r : ℂ)
    (N m : ℕ) (a : ℤ × ℤ) (b : L) (hN : 0 < N)
    (eqQ : u z = complexPointEmbedding W L Q)
    (eqP : u q = complexPointEmbedding W L P)
    (hz : S z ≠ 0) (hq : S q ≠ 0)
    (base : algebraMap L ℂ b = r - ζ q)
    (ez : (N:ℂ)*z = m*q + Λ a) (et : (N:ℂ)*t = m*r + quasi a) :
    ∃ B : L, algebraMap L ℂ B = t - ζ z := by
  obtain ⟨c,hc⟩ := gridZetaMultiple W h₁ h₂ h₃ h d u aff exactness zeroes inj Q z eqQ hz N
  obtain ⟨e,he⟩ := gridZetaMultiple W h₁ h₂ h₃ h d u aff exactness zeroes inj P q eqP hq m
  refine ⟨(m*b+c-e)/N,?_⟩
  rw [map_div₀,map_sub,map_add,map_mul,map_natCast,map_natCast,base,hc,he,ez,
    h.extendedZeta_period u exactness zeroes inj]
  apply (div_eq_iff (Nat.cast_ne_zero.mpr hN.ne' : (N:ℂ) ≠ 0)).mpr
  linear_combination -et

#print axioms gridBValue
end
end Q484.Height.SigmaPeriods
