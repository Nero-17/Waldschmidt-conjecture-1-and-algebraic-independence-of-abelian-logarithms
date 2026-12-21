import Mathlib

namespace Q484.CrystalFull
open MvPowerSeries
variable {R K : Type*} [CommRing R] [CommRing K]

noncomputable def jetModelUniversal (J : WeierstrassCurve R) :
    WeierstrassCurve.Affine (MvPowerSeries (Fin 5) R) :=
  ⟨C J.a₁ + X 0, C J.a₂ + X 1, C J.a₃ + X 2, C J.a₄ + X 3, C J.a₆ + X 4⟩

noncomputable def jetModelPolynomial (J : WeierstrassCurve R) (f : R →+* K) :
    WeierstrassCurve (MvPolynomial (Fin 5) K) :=
  ⟨MvPolynomial.C (f J.a₁) + MvPolynomial.X 0,
   MvPolynomial.C (f J.a₂) + MvPolynomial.X 1,
   MvPolynomial.C (f J.a₃) + MvPolynomial.X 2,
   MvPolynomial.C (f J.a₄) + MvPolynomial.X 3,
   MvPolynomial.C (f J.a₆) + MvPolynomial.X 4⟩

theorem jetModelUniversal_zero (J : WeierstrassCurve R) :
    (jetModelUniversal J).map constantCoeff = J := by
  cases J
  simp [WeierstrassCurve.map,jetModelUniversal]

instance jetModelUniversal_elliptic (J : WeierstrassCurve R) [J.IsElliptic] :
    (jetModelUniversal J).IsElliptic := by
  constructor
  rw [MvPowerSeries.isUnit_iff_constantCoeff,← WeierstrassCurve.map_Δ]
  change IsUnit ((jetModelUniversal J).map constantCoeff).Δ
  rw [jetModelUniversal_zero]
  exact J.isUnit_Δ

theorem jetModelUniversal_map (J : WeierstrassCurve R) (f : R →+* K) :
    (jetModelUniversal J).map (MvPowerSeries.map f) =
      (jetModelPolynomial J f).map
        (MvPolynomial.aeval (X : Fin 5 → MvPowerSeries (Fin 5) K)).toRingHom := by
  simp [WeierstrassCurve.map,jetModelUniversal,jetModelPolynomial,MvPowerSeries.algebraMap_apply]

end Q484.CrystalFull
