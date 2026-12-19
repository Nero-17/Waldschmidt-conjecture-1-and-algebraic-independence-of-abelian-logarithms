import Mathlib

open NumberField
namespace Q484.HeightFull
noncomputable section
variable {D K : Type} [Field K] [NumberField K]
    (s : D → 𝓞 K) (hs : ∀ d, s d ≠ 0)
    (R : D → Type) [∀ d, CommRing (R d)] [∀ d, Algebra (𝓞 K) (R d)]
    [∀ d, IsLocalization.Away (s d) (R d)]

include hs in
theorem actionRankAway :
    ∃ _ : ∀ d, Algebra (R d) K,
      ∀ d (x : 𝓞 K), algebraMap (R d) K (algebraMap (𝓞 K) (R d) x) = (x : K) := by
  have h (d : D) : IsUnit (algebraMap (𝓞 K) K (s d)) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr (hs d))
  refine ⟨fun d => (IsLocalization.Away.lift (S := R d) (s d) (h d)).toAlgebra, ?_⟩
  intro d x
  exact IsLocalization.Away.lift_eq (S := R d) (s d) (h d) x

#print axioms actionRankAway
end
end Q484.HeightFull
