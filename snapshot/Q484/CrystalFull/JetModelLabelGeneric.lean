import Q484.CrystalFull.JetModelLabelTriple
import Q484.CrystalFull.JetModelLabelFiber

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height IsLocalRing PowerSeries

set_option maxHeartbeats 4500000 in
open scoped Classical in
theorem jetModelLabelGeneric
    {R S K F : Type} [CommRing R] [IsLocalRing R] [CommRing S] [NormedField K] [Field F]
    [HenselianRing (PowerSeries R) (maximalIdeal (PowerSeries R))]
    (φ : F →+* K) (i : R →+* K) (inj : Function.Injective i)
    (c d : Fin 5 → R) (C D₀ : Fin 5 → F) (eqC : φ ∘ C = i ∘ c) (eqD : φ ∘ D₀ = i ∘ d)
    [((jetModelFive c d).map (Polynomial.evalRingHom 0)).IsElliptic]
    (z : K) (ev : PowerSeries R →+* K) (ex : ev X = z)
    (es : ∀ s : PowerSeries R, HasSum (fun n : ℕ => i (coeff n s)*z^n) (ev s))
    (ψ χ : PowerSeries R →+* S) (j : S →+* K) (π : S →+* ResidueField (PowerSeries R))
    (center : j.comp ψ = i.comp constantCoeff) (target : j.comp χ = ev)
    (comm₁ : ∀ a, π (ψ a) = residue (PowerSeries R) a)
    (comm : ∀ a, π (χ a) = residue (PowerSeries R) a) (localUnit : ∀ a, π a ≠ 0 → IsUnit a) :
    let Ω := FractionRing (PowerSeries K)
    let ι := (jetModelFracι K).toRingHom.comp (PowerSeries.map i)
    let W := (jetModelFive c d).map
      (Polynomial.aeval (X : PowerSeries R) : Polynomial R →ₐ[R] PowerSeries R).toRingHom
    let D := W.map (residue (PowerSeries R))
    let E := (jetModelFive C D₀).map
      ((Polynomial.aeval (jetModelFracι K X) : Polynomial K →ₐ[K] Ω).toRingHom.comp (Polynomial.mapRingHom φ))
    let U := (jetModelFive C D₀).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))
    let V := (jetModelFive C D₀).map ((Polynomial.evalRingHom z).comp (Polynomial.mapRingHom φ))
    ∀ (r₀ : E.toAffine.Point → D.toAffine.Point) (_hr₀ : TracePointResidue ι (residue (PowerSeries R)) E D r₀)
    (r₁ : U.toAffine.Point → D.toAffine.Point) (_hr₁ : TracePointResidue j π U D r₁)
    (r : V.toAffine.Point → D.toAffine.Point) (_hr : TracePointResidue j π V D r)
    {N : ℕ} (_unit : IsUnit (N : PowerSeries R))
    (_cardE : Nat.card {P : E.toAffine.Point // N • P = 0} = N^2)
    (_cardD : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (_add₀ : JetLabelAdd N r₀) (_add₁ : JetLabelAdd N r₁) (_add : JetLabelAdd N r)
    (_small : (3 ∣ N ∧ IsUnit (3:PowerSeries R) ∧
      Nat.card {P : D.toAffine.Point // (3:ℕ) • P = 0} = 3^2) ∨
      (4 ∣ N ∧ IsUnit (4:PowerSeries R) ∧ Nat.card {P : D.toAffine.Point // (4:ℕ) • P = 0} = 4^2 ∧
        Nat.card {P : D.toAffine.Point // (2:ℕ) • P = 0} = 2^2))
    {n : ℕ} (_dvd : n ∣ N),
    ∃ (e₀ : killedBy n E.toAffine.Point ≃+ killedBy n D.toAffine.Point)
      (e₁ : killedBy n U.toAffine.Point ≃+ killedBy n D.toAffine.Point)
      (e : killedBy n V.toAffine.Point ≃+ killedBy n D.toAffine.Point),
      (∀ P, (e₀ P).val = r₀ P.val) ∧ (∀ P, (e₁ P).val = r₁ P.val) ∧
      (∀ P, (e P).val = r P.val) ∧
      ∃ x y : D.toAffine.Point → PowerSeries R, ∀ T, n • T = 0 → T ≠ 0 →
        ι (x T) = affineCoords E.toAffine (jetLabelPoint e₀ T) false ∧
        ι (y T) = affineCoords E.toAffine (jetLabelPoint e₀ T) true ∧
        residue (PowerSeries R) (x T) = affineCoords D.toAffine T false ∧
        residue (PowerSeries R) (y T) = affineCoords D.toAffine T true ∧
        i (constantCoeff (x T)) = affineCoords U.toAffine (jetLabelPoint e₁ T) false ∧
        i (constantCoeff (y T)) = affineCoords U.toAffine (jetLabelPoint e₁ T) true ∧
        ev (x T) = affineCoords V.toAffine (jetLabelPoint e T) false ∧
        ev (y T) = affineCoords V.toAffine (jetLabelPoint e T) true := by
  intro Ω ι W D E U V r₀ hr₀ r₁ hr₁ r hr N unit cardE cardD add₀ add₁ add small n dvd
  letI : W.IsElliptic := jetModelLabel_good c d
  have source : E = W.map ι := (jetModelGeneric_map φ i c d C D₀ eqC eqD (jetModelFracι K)).symm
  have cu : U = W.map (j.comp ψ) := by
    rw [center]
    exact jetModelLabel_fiber φ i c d C D₀ eqC eqD 0 _ (jetModelSeriesEval_center i)
  have cv : V = W.map (j.comp χ) := by
    rw [target]
    exact jetModelLabel_fiber φ i c d C D₀ eqC eqD z _ (jetModelSeriesEval i z ev ex es)
  letI : E.IsElliptic := by rw [source]; infer_instance
  letI : U.IsElliptic := by rw [cu]; infer_instance
  letI : V.IsElliptic := by rw [cv]; infer_instance
  letI : D.IsElliptic := by unfold D; infer_instance
  obtain ⟨e₀,e₁,e,h₀,h₁,he,x,y,h⟩ := jetModelLabelTriple D W ι (jetModelLabel_inj i inj)
    ψ χ j π comm₁ comm localUnit E U V source cu cv rfl r₀ hr₀ r₁ hr₁ r hr unit cardE cardD
    add₀ add₁ add small dvd
  refine ⟨e₀,e₁,e,h₀,h₁,he,x,y,?_⟩
  intro T ht nt
  obtain ⟨sx,sy,rx,ry,cx,cy,tx,ty⟩ := h T ht nt
  rw [← RingHom.comp_apply,center] at cx cy
  rw [← RingHom.comp_apply,target] at tx ty
  exact ⟨sx,sy,rx,ry,cx,cy,tx,ty⟩

end Q484.CrystalFull
