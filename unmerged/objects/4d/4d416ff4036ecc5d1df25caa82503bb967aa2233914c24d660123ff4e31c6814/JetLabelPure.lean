import Q484.CrystalFull.JetLabel

namespace Q484.CrystalFull
open Q484.JointCrystal
open Q484.Height Q484.Crystal Q484.Upper
noncomputable section
set_option maxHeartbeats 2600000

theorem jetLabelSectionPlace {I E E' A D Y L : Type} [LinearOrder I] [Fintype I]
    [AddCommGroup E] [AddCommGroup E'] [AddCommGroup A]
    [AddCommGroup D] [AddCommGroup Y] [Field L] (N : ℕ) [NeZero N]
    (P Q : E) (hQ : N • Q = P) (j : E →+ E') (hj : Function.Injective j)
    (R' : E') (hR' : N • R' = j P)
    (b : killedBy N E ≃+ TorsionCoords I N)
    (i : (PairIndex I → Additive Lˣ) →+ E') (p : E' →+ (I → A))
    (hi : Function.Injective i) (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (r : killedBy N (Additive Lˣ) ≃+ ZMod N)
    (s : I → killedBy N A →+ E')
    (hs : ∀ k (v : killedBy N A), p (s k v) = Pi.single k v.val)
    (β₀ : killedBy N D ≃+ ZMod N × ZMod N) (β : killedBy N A ≃+ ZMod N × ZMod N)
    (t₀ : killedBy N D ≃+ killedBy N Y) (t : killedBy N A ≃+ killedBy N Y)
    :
    ∃ u : CoordinateAut (Col I (PairIndex I)) N,
      ∀ x, let a := columnSplit I N x
      let y := splitPureCopies I (ZMod N) (u x)
      y.1.1 = a.1.1 ∧
      j ((b.symm a.1.2).val + a.1.1.val • Q) =
        (∑ k, s k (((jetLabel t₀ t).trans β₀).symm (y.1.2.1 k))) +
        i ((coordinateKilledBy N (PairIndex I) r).symm y.1.2.2).val + a.1.1.val • R' ∧
      ∀ k, β₀.symm (y.2.1 0 k, y.2.1 1 k) = β₀.symm (a.2.1 0 k,a.2.1 1 k) ∧
        β₀.symm (y.2.2 0 k,y.2.2 1 k) = jetLabel t₀ t (β.symm (a.2.2 0 k,a.2.2 1 k)) := by
  obtain ⟨u,hu⟩ := curveBoxSectionPlace N P Q hQ j hj R' hR' b i p hi hex r
    s hs β₀ β t₀ t (t₀.symm.trans β₀)
  refine ⟨u, ?_⟩
  intro x a y
  obtain ⟨h₁,h₂,h₃⟩ := hu x
  refine ⟨h₁,h₂,?_⟩
  intro k
  obtain ⟨h₄,h₅⟩ := h₃ k
  exact ⟨t₀.injective h₄, t₀.injective (h₅.trans (jetLabel_spec t₀ t _).symm)⟩

end
end Q484.CrystalFull
