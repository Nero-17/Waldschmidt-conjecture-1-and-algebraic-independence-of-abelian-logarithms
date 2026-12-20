import Q484.Rank.BaseReduced
import Q484.Curve.ModelBaseObject
import Q484.Curve.ModelEtaleBase
import Q484.Rank.ClosedRealization
import Q484.Rank.ReducedField
import Q484.Geometry.Lift

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private theorem rationalClosedFactor (P B : AbelianVariety ℚ) (f : P.variety ⟶ B.variety) :
    ∃ (Z : Over (Spec (.of ℚ))) (i : Z ⟶ B.variety) (q : P.variety ⟶ Z),
      IsClosedImmersion i.left ∧ AlgebraicGeometry.IsReduced Z.left ∧
      IsProper Z.hom ∧ Surjective q.left ∧ LocallyOfFiniteType q.left ∧ q ≫ i = f := by
  have : IsProper (f.left ≫ B.variety.hom) := by rw [Over.w]; infer_instance
  have : IsProper f.left := IsProper.of_comp f.left B.variety.hom
  let W : TopologicalSpace.Closeds B.variety.left := ⟨Set.range f.left,f.left.isClosedMap.isClosed_range⟩
  let I := vanishingIdeal W
  let Z := Over.mk (I.subschemeι ≫ B.variety.hom)
  let i : Z ⟶ B.variety := Over.homMk I.subschemeι rfl
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have hr : Set.range i.left = Set.range f.left := I.range_subschemeι
  have : IsProper Z.hom := inferInstanceAs (IsProper (I.subschemeι ≫ B.variety.hom))
  have red : AlgebraicGeometry.IsReduced Z.left := by
    change AlgebraicGeometry.IsReduced (vanishingIdeal W).subscheme
    rw [AlgebraicGeometry.IsReduced.iff_of_openCover _ (vanishingIdeal W).subschemeCover.openCover]
    intro U
    change B.variety.left.affineOpens at U
    change AlgebraicGeometry.IsReduced (Spec (.of (Γ(B.variety.left, U.1) ⧸ (vanishingIdeal W).ideal U)))
    apply (AlgebraicGeometry.affine_isReduced_iff _).mpr
    apply (Ideal.isRadical_iff_quotient_reduced _).mp
    rw [vanishingIdeal_ideal]
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  letI := reduced_smooth_scheme P.variety.hom
  have hk : i.left.ker ≤ f.left.ker := by
    rw [← map_bot f.left, le_map_iff_comap_le, le_bot_iff,
      ← support_eq_top_iff, support_comap, ← top_le_iff]
    intro y _
    exact i.left.range_subset_ker_support (hr.symm ▸ (show f.left y ∈ Set.range f.left from ⟨y,rfl⟩))
  let q := IsClosedImmersion.lift i.left f.left hk
  have hq : q ≫ i.left = f.left := IsClosedImmersion.lift_fac _ _ _
  have hw : q ≫ Z.hom = P.variety.hom := by rw [← Over.w i, ← Category.assoc, hq, Over.w f]
  have : IsProper (q ≫ Z.hom) := by rw [hw]; infer_instance
  have : IsProper q := IsProper.of_comp q Z.hom
  refine ⟨Z,i,Over.homMk q hw,inferInstance,red,inferInstance,?_,
    inferInstanceAs (LocallyOfFiniteType q),Over.OverMorphism.ext hq⟩
  constructor
  intro z
  obtain ⟨x,hx⟩ := (show i.left z ∈ Set.range f.left from hr ▸ (show i.left z ∈ Set.range i.left from ⟨z,rfl⟩))
  refine ⟨x,i.left.isClosedEmbedding.injective ?_⟩
  change (q ≫ i.left) x = i.left z
  rw [hq,hx]

private theorem closedIsoOfPointImage {F : Type} [Field F] [IsAlgClosed F]
    {X Y Z : Over (Spec (.of F))} (i : X ⟶ Z) (j : Y ⟶ Z)
    [IsClosedImmersion i.left] [IsClosedImmersion j.left]
    [AlgebraicGeometry.IsReduced X.left] [AlgebraicGeometry.IsReduced Y.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (h : ∀ x : fieldSource F ⟶ Z, (∃ y : fieldSource F ⟶ X, y ≫ i = x) ↔
      ∃ y : fieldSource F ⟶ Y, y ≫ j = x) :
    ∃ e : X ≅ Y, e.hom ≫ j = i := by
  obtain ⟨a,ha⟩ := closedLift j i (fun y => (h _).mp ⟨y,rfl⟩)
  obtain ⟨b,hb⟩ := closedLift i j (fun y => (h _).mpr ⟨y,rfl⟩)
  have inv : a ≫ b = 𝟙 _ := by
    apply Over.OverMorphism.ext
    apply (cancel_mono i.left).mp
    exact congrArg (fun t : X ⟶ Z => t.left)
      (show (a ≫ b) ≫ i = 𝟙 X ≫ i by rw [Category.assoc,hb,ha,Category.id_comp])
  have inv' : b ≫ a = 𝟙 _ := by
    apply Over.OverMorphism.ext
    apply (cancel_mono j.left).mp
    exact congrArg (fun t : Y ⟶ Z => t.left)
      (show (b ≫ a) ≫ j = 𝟙 Y ≫ j by rw [Category.assoc,ha,hb,Category.id_comp])
  exact ⟨⟨a,b,inv,inv'⟩,ha⟩

/-- The reduced closed image over ℚ becomes the prescribed geometric closed
subvariety as a scheme. The domain is proper and smooth. -/
theorem sectionTwelveFourClosedImage (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
    [Algebra.IsAlgebraic ℚ F] (P B : AbelianVariety ℚ) (f : P.variety ⟶ B.variety)
    (H : AbelianVariety F) (j : H.variety ⟶ (modelBaseObject B F).variety)
    [IsClosedImmersion j.left]
    (image : ∀ x : fieldSource F ⟶ (modelBaseObject B F).variety,
      (∃ y : fieldSource F ⟶ (modelBaseObject P F).variety,
        y ≫ (Over.pullback (fieldSpecMap ℚ F)).map f = x) ↔
      ∃ y : fieldSource F ⟶ H.variety, y ≫ j = x) :
    ∃ (Z : Over (Spec (.of ℚ))) (i : Z ⟶ B.variety) (q : P.variety ⟶ Z),
      IsClosedImmersion i.left ∧ AlgebraicGeometry.IsReduced Z.left ∧
      IsProper Z.hom ∧ Surjective q.left ∧ q ≫ i = f ∧
      ∃ e : (Over.pullback (fieldSpecMap ℚ F)).obj Z ≅ H.variety, e.hom ≫ j =
        (Over.pullback (fieldSpecMap ℚ F)).map i := by
  obtain ⟨Z,i,q,cl,red,prop,sur,ft,eq⟩ := rationalClosedFactor P B f
  refine ⟨Z,i,q,cl,red,prop,sur,eq,?_⟩
  let D := Over.pullback (fieldSpecMap ℚ F)
  have : IsClosedImmersion (D.map i).left := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (Q484.Spread.baseChangeSquare (fieldSpecMap ℚ F) i).flip cl
  have : Surjective (D.map q).left := MorphismProperty.of_isPullback (P := @Surjective)
    (Q484.Spread.baseChangeSquare (fieldSpecMap ℚ F) q).flip sur
  have : LocallyOfFiniteType (D.map q).left := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
    (Q484.Spread.baseChangeSquare (fieldSpecMap ℚ F) q).flip ft
  have : LocallyOfFiniteType (D.obj Z).hom := MorphismProperty.pullback_snd _ _
    (inferInstanceAs (LocallyOfFiniteType Z.hom))
  have := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  have : AlgebraicGeometry.IsReduced (D.obj Z).left := reduced_field_pullback Z.hom F
  letI := reduced_smooth_scheme H.variety.hom
  apply closedIsoOfPointImage (D.map i) j
  intro x
  rw [← image x,← eq,Functor.map_comp]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,hz⟩ := lift_geometric_point (D.map q).left y.left
    have hw : z ≫ (D.obj P.variety).hom = (fieldSource F).hom := by
      rw [← Over.w (D.map q),← Category.assoc,hz,Over.w y]
    let u : fieldSource F ⟶ D.obj P.variety := Over.homMk z hw
    have hu : u ≫ D.map q = y := Over.OverMorphism.ext hz
    exact ⟨u,(Category.assoc u (D.map q) (D.map i)).symm.trans (congrArg (fun t => t ≫ D.map i) hu)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y ≫ D.map q, Category.assoc _ _ _⟩

end Q484.Curve

