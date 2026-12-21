import Q484.Height.DualKummer
import Q484.Height.WeierstrassKummer
import Q484.Height.ScaledKummer

namespace Q484.Height

variable {E Γ I : Type} [AddCommGroup E] [Group Γ] [DistribMulAction Γ E]
  [LinearOrder I] (N : ℕ) [Fact N.Prime] (R Q : E) (hQ : N • Q = R)
  (fixed : ∀ g : Γ, g • R = R)

/-- The Kummer hypothesis involves only projected differences. The
characterwise duality input is the invariant pairing in the basis of
Fan–Wan, pp. 29–30. -/
theorem seventh18WeierstrassLifts (b : killedBy N E ≃+ TorsionCoords I N)
    (e : ZMod N) (he : e ≠ 0) (n : ℤ)
    {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq K] [DecidableEq L]
    (W : WeierstrassCurve.Affine K)
    (basis : killedBy N (W.baseChange L).Point ≃+ (ZMod N × ZMod N))
    (P : I → W.Point) (q : I → (W.baseChange L).Point)
    (hq : ∀ i, N • q i = weierstrassBasePoint W L (P i))
    {A : Type} [AddCommGroup A] (H : AddSubgroup A)
    (π : A →+ (I → ZMod N × ZMod N)) (hπ : Function.Surjective π)
    {bound : ℕ} (hpos : 0 < H.index) (hbound : H.index ≤ bound) (hl : bound < N)
    (realize : ∀ a : H, ∃ g : weierstrassKernel W L N,
      weierstrassKummer W L N basis P q hq g = π a.val)
    (project : ∀ g : weierstrassKernel W L N, ∃ γ : Γ,
      (b (divisionCocycle N R Q hQ fixed γ)).1 = weierstrassKummer W L N basis P q hq g)
    (duality : ∀ (g : Γ) (z : killedBy N E) (p : PairIndex I)
      (x : ZMod N) (w : ZMod N × ZMod N),
      characterPair e p (b (torsionTranslate N g z)) x
        (w + x • (b (divisionCocycle N R Q hQ fixed g)).1 p.val.2) =
          characterPair e p (b z) x w) :
    ∃ (hn : N • (n • Q) = n • R) (fixed' : ∀ g : Γ, g • (n • R) = n • R),
      ∀ u : I → ZMod N × ZMod N, ∃ (g : Γ) (c : PairIndex I → ZMod N), ∀ y,
        mOneBasis N (n • R) (n • Q) hn b (markedTranslate N (n • R) fixed' g y) =
          mOneAct e (n : ZMod N) u c (mOneBasis N (n • R) (n • Q) hn b y) := by
  refine dual_kummer_lifts N R Q hQ fixed b e he n ?_ duality
  intro u
  obtain ⟨g,hg⟩ := weierstrassKummer_surjective W L N basis P q hq
    H π hπ hpos hbound hl realize u
  obtain ⟨γ,hγ⟩ := project g
  exact ⟨γ,hγ.trans hg⟩
end Q484.Height
