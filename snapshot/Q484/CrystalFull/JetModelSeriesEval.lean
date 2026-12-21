import Q484.CrystalFull.JetModelFive
import Q484.CrystalFull.JetSectionEval

namespace Q484.CrystalFull
open PowerSeries WeierstrassCurve
variable {R F K : Type*} [CommRing R] [Field F] [NormedField K]

theorem jetModelSeriesEval (i : R →+* K) (z : K) (e : PowerSeries R →+* K)
    (ex : e X = z)
    (es : ∀ s : PowerSeries R, HasSum (fun n : ℕ => i (coeff n s)*z^n) (e s)) :
    e.comp (Polynomial.aeval (X : PowerSeries R) : Polynomial R →ₐ[R] PowerSeries R).toRingHom =
      (Polynomial.evalRingHom z).comp (Polynomial.mapRingHom i) := by
  ext a
  · change e (Polynomial.aeval (X : PowerSeries R) (Polynomial.C a)) =
      ((Polynomial.C a).map i).eval z
    rw [Polynomial.aeval_C,Polynomial.map_C,Polynomial.eval_C]
    apply (es (C a)).unique
    refine (hasSum_ite_eq (0 : ℕ) (i a)).congr_fun ?_
    intro n
    by_cases h : n = 0 <;> simp [coeff_C,h]
  · change e (Polynomial.aeval (X : PowerSeries R) (Polynomial.X : Polynomial R)) =
      ((Polynomial.X : Polynomial R).map i).eval z
    rw [Polynomial.aeval_X,Polynomial.map_X,Polynomial.eval_X,ex]

theorem jetModelSeriesEval_center (i : R →+* K) :
    (i.comp constantCoeff).comp
      (Polynomial.aeval (X : PowerSeries R) : Polynomial R →ₐ[R] PowerSeries R).toRingHom =
      (Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom i) := by
  ext a
  · change i (constantCoeff (Polynomial.aeval (X : PowerSeries R) (Polynomial.C a))) =
      ((Polynomial.C a).map i).eval 0
    rw [Polynomial.aeval_C,Polynomial.map_C,Polynomial.eval_C]
    exact congrArg i (constantCoeff_C a)
  · change i (constantCoeff (Polynomial.aeval (X : PowerSeries R) (Polynomial.X : Polynomial R))) =
      ((Polynomial.X : Polynomial R).map i).eval 0
    rw [Polynomial.aeval_X,Polynomial.map_X,Polynomial.eval_X,constantCoeff_X,map_zero]

theorem jetModelSeriesEval_at (φ : F →+* K) (i : R →+* K)
    (c d : Fin 5 → R) (C D : Fin 5 → F) (eqC : φ ∘ C = i ∘ c) (eqD : φ ∘ D = i ∘ d)
    (z : K) (e : PowerSeries R →+* K)
    (he : e.comp (Polynomial.aeval (X : PowerSeries R) : Polynomial R →ₐ[R] PowerSeries R).toRingHom =
      (Polynomial.evalRingHom z).comp (Polynomial.mapRingHom i)) :
    let J := jetModelFive c d
    let E := (jetModelFive C D).map ((Polynomial.evalRingHom z).comp (Polynomial.mapRingHom φ))
    e (Polynomial.aeval (X : PowerSeries R) J.a₁) = E.a₁ ∧
    e (Polynomial.aeval (X : PowerSeries R) J.a₃) = E.a₃ ∧
    e (Polynomial.aeval (X : PowerSeries R) J.b₂) = E.b₂ := by
  intro J E
  have eq : J.map (Polynomial.mapRingHom i) =
      (jetModelFive C D).map (Polynomial.mapRingHom φ) := by
    rw [jetModelFive_map,jetModelFive_map,eqC,eqD]
  have target : J.map (e.comp
      (Polynomial.aeval (X : PowerSeries R) : Polynomial R →ₐ[R] PowerSeries R).toRingHom) = E := by
    rw [he]
    exact congrArg (fun W => WeierstrassCurve.map W (Polynomial.evalRingHom z)) eq
  refine ⟨congrArg WeierstrassCurve.a₁ target,congrArg WeierstrassCurve.a₃ target,?_⟩
  have h := congrArg WeierstrassCurve.b₂ target
  rw [WeierstrassCurve.map_b₂] at h
  exact h

theorem jetModelSeriesEval_five (φ : F →+* K) (i : R →+* K)
    (c d : Fin 5 → R) (C D : Fin 5 → F) (eqC : φ ∘ C = i ∘ c) (eqD : φ ∘ D = i ∘ d)
    (u : F) (e : PowerSeries R →+* K) (ex : e X = φ u)
    (es : ∀ s : PowerSeries R, HasSum (fun n : ℕ => i (coeff n s)*(φ u)^n) (e s)) :
    let J := jetModelFive c d
    let E := (jetModelFive C D).map ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ))
    e (Polynomial.aeval (X : PowerSeries R) J.a₁) = E.a₁ ∧
    e (Polynomial.aeval (X : PowerSeries R) J.a₃) = E.a₃ ∧
    e (Polynomial.aeval (X : PowerSeries R) J.b₂) = E.b₂ :=
  jetModelSeriesEval_at φ i c d C D eqC eqD (φ u) e (jetModelSeriesEval i (φ u) e ex es)

theorem jetModelSeriesEval_five_center (φ : F →+* K) (i : R →+* K)
    (c d : Fin 5 → R) (C D : Fin 5 → F) (eqC : φ ∘ C = i ∘ c) (eqD : φ ∘ D = i ∘ d) :
    let J := jetModelFive c d
    let E := (jetModelFive C D).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))
    (i.comp constantCoeff) (Polynomial.aeval (X : PowerSeries R) J.a₁) = E.a₁ ∧
    (i.comp constantCoeff) (Polynomial.aeval (X : PowerSeries R) J.a₃) = E.a₃ ∧
    (i.comp constantCoeff) (Polynomial.aeval (X : PowerSeries R) J.b₂) = E.b₂ :=
  jetModelSeriesEval_at φ i c d C D eqC eqD 0 (i.comp constantCoeff) (jetModelSeriesEval_center i)

end Q484.CrystalFull
