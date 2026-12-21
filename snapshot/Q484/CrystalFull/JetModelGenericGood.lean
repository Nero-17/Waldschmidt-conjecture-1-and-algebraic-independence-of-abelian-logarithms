import Q484.CrystalFull.JetModelGeneric
import Q484.CrystalFull.JetModelInvariant

namespace Q484.CrystalFull
open WeierstrassCurve PowerSeries
variable {R F K Ω : Type*} [CommRing R] [Field F] [NormedField K] [Field Ω] [Algebra K Ω]

theorem jetModelGeneric_good (φ : F →+* K) (i : R →+* K)
    (c d : Fin 5 → R) (C D : Fin 5 → F) (eqC : φ ∘ C = i ∘ c) (eqD : φ ∘ D = i ∘ d)
    [((jetModelFive c d).map (Polynomial.evalRingHom 0)).IsElliptic]
    (ι : PowerSeries K →ₐ[K] Ω) :
    ((jetModelFive C D).map
      ((Polynomial.aeval (ι X) : Polynomial K →ₐ[K] Ω).toRingHom.comp
        (Polynomial.mapRingHom φ))).IsElliptic := by
  rw [← jetModelGeneric_map φ i c d C D eqC eqD ι]
  constructor
  rw [WeierstrassCurve.map_Δ,RingHom.comp_apply]
  apply IsUnit.map
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have e : constantCoeff.comp
      (Polynomial.aeval (X : PowerSeries R) : Polynomial R →ₐ[R] PowerSeries R).toRingHom =
      Polynomial.evalRingHom 0 := by
    ext x
    · change constantCoeff (Polynomial.aeval (X : PowerSeries R) (Polynomial.C x)) =
        (Polynomial.C x).eval 0
      rw [Polynomial.aeval_C,Polynomial.eval_C]
      exact constantCoeff_C x
    · change constantCoeff (Polynomial.aeval (X : PowerSeries R) (Polynomial.X : Polynomial R)) =
        (Polynomial.X : Polynomial R).eval 0
      rw [Polynomial.aeval_X,constantCoeff_X,Polynomial.eval_X]
  rw [← RingHom.comp_apply,e]
  exact jetModel_unit (jetModelFive c d)

end Q484.CrystalFull
