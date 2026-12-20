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
  refine ⟨isNoetherianRing_of_isLocalization (Submonoid.powers s) R, inferInstance, ?_⟩
  exact IsFractionRing.of_isLocalization (Submonoid.powers s) R K
#check IsLocalization.isFractionRing
#check IsFractionRing.of_isLocalization
#check IsFractionRing.of_domain
#check IsLocalization.injective_of_map_algebraMap_zero
#check IsFractionRing.to_map_eq_zero_iff
end Q484.HeightFull
