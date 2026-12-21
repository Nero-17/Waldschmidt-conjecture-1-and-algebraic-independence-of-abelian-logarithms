import Q484.CrystalFull.JetModelGenericGood
import Q484.CrystalFull.JetModelFrac
import Q484.CrystalFull.JetModelSeriesEval

namespace Q484.CrystalFull
open PowerSeries WeierstrassCurve
variable {R F K : Type} [CommRing R] [Field F] [NormedField K]

theorem jetModelLabel_inj (i : R →+* K) (hi : Function.Injective i) :
    Function.Injective ((jetModelFracι K).toRingHom.comp (PowerSeries.map i)) := by
  refine (jetModelFrac_inj K).comp ?_
  intro g h e
  change PowerSeries.map i g = PowerSeries.map i h at e
  ext n
  apply hi
  simpa only [PowerSeries.coeff_map] using congrArg (PowerSeries.coeff n) e

theorem jetModelLabel_fiber (φ : F →+* K) (i : R →+* K)
    (c d : Fin 5 → R) (C D : Fin 5 → F) (eqC : φ ∘ C = i ∘ c) (eqD : φ ∘ D = i ∘ d)
    (z : K) (e : PowerSeries R →+* K)
    (he : e.comp (Polynomial.aeval (X : PowerSeries R) : Polynomial R →ₐ[R] PowerSeries R).toRingHom =
      (Polynomial.evalRingHom z).comp (Polynomial.mapRingHom i)) :
    (jetModelFive C D).map ((Polynomial.evalRingHom z).comp (Polynomial.mapRingHom φ)) =
    ((jetModelFive c d).map
      (Polynomial.aeval (X : PowerSeries R) : Polynomial R →ₐ[R] PowerSeries R).toRingHom).map e := by
  have eq : (jetModelFive c d).map (Polynomial.mapRingHom i) =
      (jetModelFive C D).map (Polynomial.mapRingHom φ) := by
    rw [jetModelFive_map,jetModelFive_map,eqC,eqD]
  rw [WeierstrassCurve.map_map,he]
  exact congrArg (fun W => WeierstrassCurve.map W (Polynomial.evalRingHom z)) eq.symm

theorem jetModelLabel_good (c d : Fin 5 → R)
    [((jetModelFive c d).map (Polynomial.evalRingHom 0)).IsElliptic] :
    ((jetModelFive c d).map
      (Polynomial.aeval (X : PowerSeries R) : Polynomial R →ₐ[R] PowerSeries R).toRingHom).IsElliptic := by
  constructor
  rw [WeierstrassCurve.map_Δ,PowerSeries.isUnit_iff_constantCoeff]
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
