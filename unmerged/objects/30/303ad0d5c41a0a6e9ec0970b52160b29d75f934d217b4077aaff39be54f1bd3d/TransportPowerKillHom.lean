import Q484.SingleCrystal.TransportPowerKillGraph
namespace Q484.SingleCrystal
open Q484.Crystal Filter MvPolynomial

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    {ι σ : Type*} [Finite ι] {p r : ℕ}

theorem transportPowerKillGraphHom (hp : p.Prime) (hq : 1 < p^r)
    (P D : ι → MvPolynomial σ (traceTransportBall K))
    (hu : ∀ i j, ‖((P i).coeff j : K) ^ (p^r) - ((P i).coeff j : K)‖ < 1)
    (hv : ∀ i j, ‖((D i).coeff j : K) ^ (p^r) - ((D i).coeff j : K)‖ < 1)
    [Fact p.Prime] :
    ∀ᶠ n : ℕ in atTop, ∀ {S T : Type*} [CommRing S] [CharP S p] [CommRing T]
      (f : traceTransportBall K →+* S) (a : σ → S)
      (x y : T →+* S) (z : ι → T) (coeff : traceTransportBall K →+* T),
      (∀ i, x (z i) * eval₂ f a (D i) = eval₂ f a (P i)) →
      (∀ i, y (z i) * eval₂ f (fun j => a j^(p^r)) (D i) =
        eval₂ f (fun j => a j^(p^r)) (P i)) →
      (∀ i, IsUnit (eval₂ f a (D i))) →
      (∀ c, y (coeff c) = x (coeff c)^(p^r)) →
      Function.Surjective (eval₂Hom coeff z) →
      (iterateFrobenius S p (r*(n+1))).comp x = (iterateFrobenius S p (r*n)).comp y := by
  filter_upwards [transportPowerKillGraph hp hq P D hu hv]
    with n hn S T _ _ _ f a x y z coeff hx hy hd hc hs
  let l := (iterateFrobenius S p (r*(n+1))).comp x
  let m := (iterateFrobenius S p (r*n)).comp y
  have eq : l.comp (eval₂Hom coeff z) = m.comp (eval₂Hom coeff z) := by
    ext i
    · simp only [RingHom.comp_apply, eval₂Hom_C, l,m,iterateFrobenius_def,hc,pow_mul]
      rw [pow_succ',pow_mul]
    · simp only [RingHom.comp_apply,eval₂Hom_X,l,m,iterateFrobenius_def,pow_mul]
      exact hn f a i _ _ (hx i) (hy i) (hd i)
  apply RingHom.ext
  intro t
  obtain ⟨u,rfl⟩ := hs t
  exact DFunLike.congr_fun eq u

theorem transportPowerKillCurve (hp : p.Prime) (hq : 1 < p^r)
    (A B : WeierstrassCurve.Affine (traceTransportBall K))
    (h : ∀ c : WeierstrassCurve.Affine (traceTransportBall K) → traceTransportBall K,
      c = WeierstrassCurve.a₁ ∨ c = WeierstrassCurve.a₂ ∨ c = WeierstrassCurve.a₃ ∨
      c = WeierstrassCurve.a₄ ∨ c = WeierstrassCurve.a₆ →
      ‖(c B:K) - (c A:K)^(p^r)‖ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : WeierstrassCurve.Affine (traceTransportBall K)),
      TraceFrobRelated p (r*n) B W → TraceFrobRelated p (r*(n+1)) A W := by
  have step (x y : traceTransportBall K) (hxy : ‖(y:K) - (x:K)^(p^r)‖ < 1) :
      ∀ᶠ n : ℕ in atTop, ∀ z : traceTransportBall K, z-y^(p^(r*n)) ∈ Ideal.span {(p:traceTransportBall K)} →
        z-x^(p^(r*(n+1))) ∈ Ideal.span {(p:traceTransportBall K)} := by
    filter_upwards [transportPowerKillBall hp hq y (x^(p^r)) (by simpa only [Subring.coe_pow] using hxy)]
      with n hn z hz
    rw [pow_mul] at hz
    rw [pow_mul,pow_succ',pow_mul]
    simpa only [sub_add_sub_cancel] using (Ideal.span {(p:traceTransportBall K)}).add_mem hz hn
  filter_upwards [step A.a₁ B.a₁ (h _ (.inl rfl)),step A.a₂ B.a₂ (h _ (.inr (.inl rfl))),
    step A.a₃ B.a₃ (h _ (.inr (.inr (.inl rfl)))), step A.a₄ B.a₄ (h _ (.inr (.inr (.inr (.inl rfl))))),
    step A.a₆ B.a₆ (h _ (.inr (.inr (.inr (.inr rfl)))))] with n h₁ h₂ h₃ h₄ h₆ W hw
  exact ⟨h₁ _ hw.1,h₂ _ hw.2.1,h₃ _ hw.2.2.1,h₄ _ hw.2.2.2.1,h₆ _ hw.2.2.2.2⟩

#print axioms transportPowerKillGraphHom
#print axioms transportPowerKillCurve
end Q484.SingleCrystal
