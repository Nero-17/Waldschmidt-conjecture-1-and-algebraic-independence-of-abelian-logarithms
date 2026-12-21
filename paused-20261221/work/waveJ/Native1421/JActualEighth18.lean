import JActualSeventh18
import Q484.Height.GeometricPair
import Q484.Height.WeierstrassKummer
import Q484.Height.ScaledKummer

namespace Q484.Height

variable {E Γ I : Type} [AddCommGroup E] [Group Γ] [DistribMulAction Γ E]
  [LinearOrder I] (N : ℕ) [Fact N.Prime] (R Q : E) (hQ : N • Q = R)
  (fixed : ∀ g : Γ, g • R = R)

/-- The Kummer hypothesis involves only projected differences. The
characterwise duality input is the invariant pairing in the basis of
Fan–Wan, pp. 29–30. -/
theorem eighth18GeometricLifts (b : killedBy N E ≃+ TorsionCoords I N)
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
    (pair : PairIndex I → killedBy N E →+
      ((ZMod N × (ZMod N × ZMod N)) →+ ZMod N))
    (elliptic : ∀ p y w, pair p y (0,w) = e * markDet ((b y).1 p.val.1) w)
    (toric : ∀ p y, (b y).1 = 0 → pair p y (1,0) = -(b y).2 p)
    (pure : ∀ (g : Γ) z, (b (torsionTranslate N g z)).1 = (b z).1)
    (mark : ∀ (g : Γ) z (p : PairIndex I), pair p (torsionTranslate N g z)
      (1,(b (divisionCocycle N R Q hQ fixed g)).1 p.val.2) = pair p z (1,0)) :
    ∃ (hn : N • (n • Q) = n • R) (fixed' : ∀ g : Γ, g • (n • R) = n • R),
      ∀ u : I → ZMod N × ZMod N, ∃ (g : Γ) (c : PairIndex I → ZMod N), ∀ y,
        mOneBasis N (n • R) (n • Q) hn b (markedTranslate N (n • R) fixed' g y) =
          mOneAct e (n : ZMod N) u c (mOneBasis N (n • R) (n • Q) hn b y) := by
  refine seventh18WeierstrassLifts N R Q hQ fixed b e he n W basis P q hq H π hπ
    hpos hbound hl realize project ?_
  intro g z p x w
  exact characterPair_from_dual b e p (pair p) (elliptic p) (toric p) z
    (torsionTranslate N g z) _ (pure g z) (mark g z p) x w
end Q484.Height
