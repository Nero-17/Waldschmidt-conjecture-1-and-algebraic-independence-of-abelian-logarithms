import N24ScaledPair
import N24WindowScale

namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine Filter

set_option maxHeartbeats 1800000 in
theorem scaledKummerOnCommonWindow {I K : Type} [Field K] (E E₀ : WeierstrassCurve.Affine K)
    (L : Type) [Field L] [Algebra K L] [DecidableEq L] [DecidableEq K]
    (P : I → E.Point) (q : Nat.Primes → ℕ → I → Point (E.baseChange L))
    (hq : ∀ l i, l.val • q l 0 i = weierstrassBasePoint E L (P i))
    (step : ∀ l n i, l.val • q l (n+1) i = q l n i)
    (finiteIndex : 0 < (adelicKummerMap E L P q hq step).range.index)
    {S : ℕ → Finset ℕ} {y : ℕ → ℕ} (hy : Tendsto y atTop atTop)
    (lower : ∀ᶠ r in atTop, ∀ p ∈ S r, y r ≤ p)
    (a : ℤ) (ha : a ≠ 0)
    (actions : ∀ᶠ l : Nat.Primes in cofinite,
      Function.Surjective (fun z : Point (E.baseChange L) => l.val • z) ∧
      ∃ s : L ≃ₐ[K] L, s ∈ weierstrassKernel E₀ L l.val ∧
        letI := weierstrassAction E L
        ∀ z : killedBy l.val (Point (E.baseChange L)), s • z.val = -z.val) :
    ∀ᶠ r in atTop, ∀ l : Nat.Primes, l.val ∈ S r →
      ∀ (basis : killedBy l.val (Point (E.baseChange L)) ≃+ (ZMod l.val × ZMod l.val))
        (u : I → ZMod l.val × ZMod l.val),
        letI := weierstrassAction E L
        ∃ h : curveKernelPair E E₀ L l.val, ∀ i,
          h.val • (a • q l 0 i) - a • q l 0 i = (basis.symm (u i)).val := by
  filter_upwards [curve_window_pair_scale hy lower a ha actions, lower,
    hy.eventually (eventually_gt_atTop (adelicKummerMap E L P q hq step).range.index)]
    with r hr hlo hN
  intro l hl basis u
  letI : Fact l.val.Prime := ⟨l.property⟩
  obtain ⟨⟨div,s,hs₀,hs⟩,ha',ht⟩ := hr l hl
  exact curveKummer_pair_scaled E E₀ L l.val basis P q hq step div finiteIndex
    (lt_of_lt_of_le hN (hlo l.val hl)) ht s hs₀ hs a ha' u

end Q484.JointCrystal
