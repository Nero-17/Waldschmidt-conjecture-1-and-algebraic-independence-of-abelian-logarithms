import Q484.HeightFull.ActionRankAway
import Q484.HeightFull.ActionRankBaseRing

open NumberField
namespace Q484.HeightFull

theorem actionRankLocalized {D K : Type} [Field K] [NumberField K]
    (s : D → 𝓞 K) (hs : ∀ d, s d ≠ 0)
    (R : D → Type) [∀ d, CommRing (R d)] [∀ d, Algebra (𝓞 K) (R d)]
    [∀ d, IsLocalization.Away (s d) (R d)] :
    ∃ _ : ∀ d, Algebra (R d) K,
      (∀ d (x : 𝓞 K), algebraMap (R d) K (algebraMap (𝓞 K) (R d) x) = (x : K)) ∧
      ∀ d, IsNoetherianRing (R d) ∧ IsDomain (R d) ∧ IsFractionRing (R d) K := by
  obtain ⟨inst, hu⟩ := actionRankAway s hs R
  letI := inst
  exact ⟨inst, hu, fun d => actionRankBaseRing (s d) (hs d) (R d) (hu d)⟩

#print axioms actionRankLocalized
end Q484.HeightFull
