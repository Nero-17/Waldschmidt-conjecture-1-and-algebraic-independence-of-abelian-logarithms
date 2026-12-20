import Q484.Unnumbered.ChordGenericSlopeN6
import Q484.Unnumbered.ChordScaleN6
import Q484.Unnumbered.OmegaTransportN6
namespace Q484.Unnumbered
open WeierstrassCurve.Projective CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true
local notation "Ω" => AlgebraicClosure ℚ

theorem chord_stalk (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    [IsIntegral (powerBaseObject E).variety.left]
    [CharZero (powerBaseObject E).variety.left.functionField]
    [Algebra Ω (powerBaseObject E).variety.left.functionField]
    (y : (powerBaseObject E).pointsOver (powerBaseObject E).variety.left.functionField)
    (hf : y.toMul.left = (powerBaseObject E).variety.left.fromSpecStalk
      (genericPoint (powerBaseObject E).variety.left))
    (x : (powerBaseObject E).points)
    (hp : (c.rep Ω ((extendedPoints E).symm x)).val 2 ≠ 0)
    (U : (powerBaseObject E).variety.left.Opens)
    (s : Fin 3 → Γ((powerBaseObject E).variety.left,U))
    (hy : y.toMul.left (⊥ : PrimeSpectrum (powerBaseObject E).variety.left.functionField) ∈ U)
    (hz : (y.toMul.left ≫ (pointTranslation x).left)
      (⊥ : PrimeSpectrum (powerBaseObject E).variety.left.functionField) ∈ U)
    (hu : genericPoint (powerBaseObject E).variety.left ∈ U)
    (hs : ∀ i, (powerBaseObject E).variety.left.presheaf.germ U _ hu (s i) =
      (c.rep _ (omegaForget E y)).val i) :
    chordCleared
      (fun i => algebraMap Ω (powerBaseObject E).variety.left.functionField
        ((c.rep Ω ((extendedPoints E).symm x)).val i))
      (fun i => sectionValue U (s i) y.toMul.left hy)
      (fun i => sectionValue U (s i) (y.toMul.left ≫ (pointTranslation x).left) hz) := by
  let F := (powerBaseObject E).variety.left.functionField
  have hη : y.toMul.left (⊥ : PrimeSpectrum F) = genericPoint (powerBaseObject E).variety.left := by
    rw [hf, Subsingleton.elim (α := PrimeSpectrum F) (⊥ : PrimeSpectrum F)
      (IsLocalRing.closedPoint ((powerBaseObject E).variety.left.presheaf.stalk
        (genericPoint (powerBaseObject E).variety.left)))]
    exact Scheme.fromSpecStalk_closedPoint _
  have hg := translation_generic_point E y hη x
  change (pointTranslation x).left (y.toMul.left (⊥ : PrimeSpectrum F)) = _ at hg
  rw [hη] at hg
  obtain ⟨v,hv⟩ := omega_transport_germ E c y hf (pointTranslation x) hg U s hy hz hu hs
  have hq : (fun i => sectionValue U (s i) y.toMul.left hy) = (c.rep F (omegaForget E y)).val := by
    letI : Nonempty U := ⟨⟨_,hu⟩⟩
    funext i
    refine Eq.trans ?_ (hs i)
    generalize y.toMul.left = f at hf hy ⊢
    subst f
    exact stollGenericValue (powerBaseObject E).variety U (s i)
  have hc : omegaForget E ((powerBaseObject E).extend F x) =
      restrictPoints E.variety (ellipticFieldArrow (algebraMap Ω F)) ((extendedPoints E).symm x) := by
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change 𝟙 _ ≫ (fieldSpecMap Ω F ≫ x.toMul.left) ≫ pullback.fst E.variety.hom (fieldSpecMap ℚ Ω) =
      fieldSpecMap Ω F ≫ x.toMul.left ≫ pullback.fst E.variety.hom (fieldSpecMap ℚ Ω)
    exact (Category.id_comp _).trans (Category.assoc _ _ _)
  obtain ⟨u,hu'⟩ := c.base (algebraMap Ω F) ((extendedPoints E).symm x)
  rw [← hc] at hu'
  have h2 : (c.rep F (omegaForget E ((powerBaseObject E).extend F x))).val 2 ≠ 0 := by
    intro h
    have hn := congrFun hu' 2
    change (u : F) * _ = algebraMap Ω F _ at hn
    rw [h,mul_zero] at hn
    exact (map_ne_zero_iff _ (algebraMap Ω F).injective).mpr hp hn.symm
  have he := (chord_generic_slope E c y hη x h2).2.2.2
  rw [hq]
  have out := chord_scale_forward _ _ _ (u : F) 1 (v : F) he
  rw [one_smul] at out
  change (u : F) • _ = _ at hu'
  change (v : F) • _ = _ at hv
  rw [hu',hv] at out
  exact out

#print axioms chord_stalk
end
end Q484.Unnumbered

