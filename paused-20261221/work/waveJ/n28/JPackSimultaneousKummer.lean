import JPackKummerWindow
namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine Filter

set_option maxHeartbeats 2200000 in
theorem simultaneousScaledKummer {I I₂ K : Type} [Field K] (E E₂ : WeierstrassCurve.Affine K)
    (L : Type) [Field L] [Algebra K L] [DecidableEq L] [DecidableEq K]
    (P : I → E.Point) (q : Nat.Primes → ℕ → I → Point (E.baseChange L))
    (hq : ∀ l i, l.val • q l 0 i = weierstrassBasePoint E L (P i))
    (step : ∀ l n i, l.val • q l (n+1) i = q l n i)
    (finiteIndex : 0 < (adelicKummerMap E L P q hq step).range.index)
    (P₂ : I₂ → E₂.Point) (q₂ : Nat.Primes → ℕ → I₂ → Point (E₂.baseChange L))
    (hq₂ : ∀ l i, l.val • q₂ l 0 i = weierstrassBasePoint E₂ L (P₂ i))
    (step₂ : ∀ l n i, l.val • q₂ l (n+1) i = q₂ l n i)
    (finiteIndex₂ : 0 < (adelicKummerMap E₂ L P₂ q₂ hq₂ step₂).range.index)
    {S : ℕ → Finset ℕ} {y : ℕ → ℕ} (hy : Tendsto y atTop atTop)
    (lower : ∀ᶠ r in atTop, ∀ p ∈ S r, y r ≤ p)
    (a : ℤ) (ha : a ≠ 0)
    (a₂ : ℤ) (ha₂ : a₂ ≠ 0)
    (actions : ∀ᶠ l : Nat.Primes in cofinite,
      Function.Surjective (fun z : Point (E.baseChange L) => l.val • z) ∧
      ∃ s : L ≃ₐ[K] L, s ∈ weierstrassKernel E₂ L l.val ∧
        letI := weierstrassAction E L
        ∀ z : killedBy l.val (Point (E.baseChange L)), s • z.val = -z.val)
    (actions₂ : ∀ᶠ l : Nat.Primes in cofinite,
      Function.Surjective (fun z : Point (E₂.baseChange L) => l.val • z) ∧
      ∃ s : L ≃ₐ[K] L, s ∈ weierstrassKernel E L l.val ∧
        letI := weierstrassAction E₂ L
        ∀ z : killedBy l.val (Point (E₂.baseChange L)), s • z.val = -z.val) :
    ∀ᶠ r in atTop, ∀ l : Nat.Primes, l.val ∈ S r →
      (∀ (basis : killedBy l.val (Point (E.baseChange L)) ≃+ (ZMod l.val × ZMod l.val))
        (u : I → ZMod l.val × ZMod l.val),
        letI := weierstrassAction E L
        ∃ h : curveKernelPair E E₂ L l.val, ∀ i,
          h.val • (a • q l 0 i) - a • q l 0 i = (basis.symm (u i)).val) ∧
      (∀ (basis : killedBy l.val (Point (E₂.baseChange L)) ≃+ (ZMod l.val × ZMod l.val))
        (u : I₂ → ZMod l.val × ZMod l.val),
        letI := weierstrassAction E₂ L
        ∃ h : curveKernelPair E₂ E L l.val, ∀ i,
          h.val • (a₂ • q₂ l 0 i) - a₂ • q₂ l 0 i = (basis.symm (u i)).val) := by
  filter_upwards [scaledKummerOnCommonWindow E E₂ L P q hq step finiteIndex hy lower a ha actions,
    scaledKummerOnCommonWindow E₂ E L P₂ q₂ hq₂ step₂ finiteIndex₂ hy lower a₂ ha₂ actions₂]
    with r h₁ h₂
  exact fun l hl => ⟨h₁ l hl,h₂ l hl⟩

end Q484.JointCrystal
