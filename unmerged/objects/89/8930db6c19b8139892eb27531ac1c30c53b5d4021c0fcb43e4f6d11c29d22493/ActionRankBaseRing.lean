import Mathlib
open NumberField
namespace Q484.HeightFull

theorem actionRankBaseRing {K : Type} [Field K] [NumberField K]
    (s : 𝓞 K) (hs : s ≠ 0) (R : Type) [CommRing R] [Algebra (𝓞 K) R]
    [IsLocalization.Away s R] [Algebra R K]
    (hu : ∀ x : 𝓞 K, algebraMap R K (algebraMap (𝓞 K) R x) = (x : K)) :
    IsNoetherianRing R ∧ IsDomain R ∧ IsFractionRing R K := by
  haveI : IsScalarTower (𝓞 K) R K := IsScalarTower.of_algebraMap_eq fun x => (hu x).symm
  haveI : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R
    (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
  refine ⟨IsLocalization.isNoetherianRing (Submonoid.powers s) R inferInstance, inferInstance, ?_⟩
  exact IsFractionRing.isFractionRing_of_isLocalization (M := Submonoid.powers s) R K (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
end Q484.HeightFull
