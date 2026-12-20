import Q484.Unnumbered.OmegaRegularN6
import Q484.Unnumbered.OmegaOpenInfiniteN6
import Q484.Unnumbered.OmegaFiniteN6
import Q484.Unnumbered.OmegaGenericNonconstantN6
import Q484.Curve.StollDualGeneric
import Q484.Geometry.AdaptedParameters

namespace Q484.Unnumbered
open WeierstrassCurve.Projective CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true

theorem omegaCommonOpenN6 (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    [IsIntegral (powerBaseObject E).variety.left] :
    let X := (powerBaseObject E).variety
    let F := X.left.functionField
    ∃ (_ : CharZero F) (_ : Algebra Ω F) (y : (powerBaseObject E).pointsOver F),
      y.toMul.left = X.left.fromSpecStalk (genericPoint X.left) ∧
      y.toMul.left (⊥ : PrimeSpectrum F) = genericPoint X.left ∧
      (c.rep F (omegaForget E y)).val 2 ≠ 0 ∧
      ∃ (U : X.left.Opens) (hu : genericPoint X.left ∈ U)
        (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ U) (s : Fin 3 → Γ(X.left,U)),
        (∀ i, X.left.presheaf.germ U _ hu (s i) = (c.rep F (omegaForget E y)).val i) ∧
        (∀ i, sectionValue U (s i) y.toMul.left hy = (c.rep F (omegaForget E y)).val i) ∧
        Set.Infinite {x : (powerBaseObject E).points | pointSupport X x.toMul ∈ U} ∧
        ∀ (x : fieldSource Ω ⟶ X) (hx : pointSupport X x ∈ U),
          let p := fun i => sectionValue U (s i) x.left hx
          p 2 ≠ 0 ∧ (descentProjective Ω).Nonsingular p := by
  intro X F
  obtain ⟨ch,alg,y,hf,⟨U,hu,s,hs⟩,_⟩ := omegaSections E c
  have he : y.toMul.left (⊥ : PrimeSpectrum F) = genericPoint X.left := by
    rw [hf, Subsingleton.elim (α := PrimeSpectrum F) (⊥ : PrimeSpectrum F)
      (IsLocalRing.closedPoint (X.left.presheaf.stalk (genericPoint X.left)))]
    exact Scheme.fromSpecStalk_closedPoint
  have hz := omega_finite E c y (omegaGeneric_nonconstant E c y he)
  obtain ⟨V,hv,h,ev⟩ := omegaRegularN6 X U hu s (c.rep F (omegaForget E y)) hs hz
  have hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ V := he.symm ▸ hv
  let t := fun i => X.left.presheaf.map (homOfLE h).op (s i)
  have ht (i) : X.left.presheaf.germ V _ hv (t i) = (c.rep F (omegaForget E y)).val i :=
    (X.left.presheaf.germ_res_apply (homOfLE h) _ hv (s i)).trans (hs i)
  refine ⟨ch,alg,y,hf,he,hz,V,hv,hy,t,ht,?_,omegaOpenInfiniteN6 E c V ⟨_,hv⟩,?_⟩
  · intro i
    refine Eq.trans ?_ (ht i)
    generalize y.toMul.left = f at hf hy ⊢
    subst f
    letI : Nonempty V := ⟨⟨_,hv⟩⟩
    exact stollGenericValue X V (t i)
  intro x hx
  have eq : (fun i => sectionValue V (t i) x.left hx) =
      (fun i => sectionValue U (s i) x.left (h hx)) :=
    funext fun i => sectionValue_restrict X x h (s i) hx
  change (fun i => sectionValue V (t i) x.left hx) 2 ≠ 0 ∧ (descentProjective Ω).Nonsingular (fun i => sectionValue V (t i) x.left hx)
  rw [eq]
  exact ev x hx

#print axioms omegaCommonOpenN6
end Q484.Unnumbered

