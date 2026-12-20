import Q484.HeightFull.RankArchGeneratedFrame
namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid Q484.Signed Q484.Mixed NormedSpace PowerSeries
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

theorem rankArchGeneratedFrameMap {I : Type} [LinearOrder I] [Fintype I]
    (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime]
    (R₀ : PowerSeries ℚ_[p]) (l : ℚ_[p]ˣ →* Multiplicative ℚ_[p])
    (hl : NormalizedLog p (RingHom.id ℚ_[p]) l)
    (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p])
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (m : ℕ)
    (logp : ℚ_[p] → ℚ_[p]) (hlog : logp p = 0)
    (hmul : ∀ x y : ℚ_[p], x ≠ 0 → y ≠ 0 → logp (x*y) = logp x + logp y)
    (he : ∀ y : ℚ_[p], ‖y‖ ≤ twistRadius p → logp (exp y) = y)
    (D : PairIndex I → ℚˣ) :
    let B := fun i => m • P i
    let d := fun a : (W.map (Int.castRingHom ℚ)).Point => (Nat.sqrt (bernardiX a).den : ℚ)
    let S := bernardiSum (R₀ + C ((W.b₂ : ℚ_[p])/12))
    let t := fun a => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p])) R₀ (q a) -
      1 / (markedOrbitS (W.map (Int.castRingHom ℚ)) a : ℚ_[p])
    let x := rank63Frame W p R₀ l q P m
    (∀ j, (D j : ℚ) = orbitDRatio B d j) →
    (∀ j, orbitΘ B q S j ≠ 0) →
    ∀ (E : Type) [NontriviallyNormedField E] [NormedAlgebra ℚ_[p] E]
      (params : MarkParam I (PairIndex I) → E),
    (∀ j, params j = algebraMap ℚ_[p] E (x j)) →
    let f := algebraMap ℚ_[p] E
    (∀ i, params (.inl (.inl (i,0))) = f (q (B i))) ∧
    (∀ i, params (.inl (.inl (i,1))) = f (t (B i))) ∧
    ∀ j, params (.inl (.inr j)) =
      f (logp (((D j : ℚ) : ℚ_[p]) / orbitΘ B q S j) + orbitTq B q t j) := by
  intro B d S t x hD hΘ E _ _ params frame f
  obtain ⟨hz,ht,hg⟩ := rankArchGeneratedFrame W p R₀ l hl q P m logp hlog hmul he D hD hΘ
  exact ⟨fun i => (frame _).trans (congrArg f (hz i)),fun i => (frame _).trans (congrArg f (ht i)),
    fun j => (frame _).trans (congrArg f (hg j))⟩
#print axioms rankArchGeneratedFrameMap
end Q484.HeightFull
