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

private theorem rationalClosedFactorN7 (P B : AbelianVariety ℚ) (f : P.variety ⟶ B.variety) :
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

theorem sectionTwelveRationalSplitN7 (P : AbelianVariety ℚ) (r : P.variety ⟶ P.variety)
    (idem : r ≫ r = r) :
    ∃ (T : Over (Spec (.of ℚ))) (t : T ⟶ P.variety) (s : P.variety ⟶ T),
      IsClosedImmersion t.left ∧ AlgebraicGeometry.IsReduced T.left ∧ IsProper T.hom ∧
      Surjective s.left ∧ s ≫ t = r ∧ t ≫ s = 𝟙 T := by
  obtain ⟨T,t,s,cl,red,prop,sur,ft,eq⟩ := rationalClosedFactorN7 P P r
  refine ⟨T,t,s,cl,red,prop,sur,eq,?_⟩
  have hdom : IsDominant s.left := ⟨s.left.surjective.denseRange⟩
  have st : (s ≫ t) ≫ (s ≫ t) = s ≫ t := by rw [eq,idem]
  have fix : t ≫ s ≫ t = t := by
    apply Over.OverMorphism.ext
    refine ext_of_isDominant_of_isSeparated P.variety.hom
      ((Over.w (t ≫ s ≫ t)).trans (Over.w t).symm) s.left ?_
    exact congrArg (fun a : P.variety ⟶ P.variety => a.left)
      ((Category.assoc s t (s ≫ t)).symm.trans st)
  apply Over.OverMorphism.ext
  apply (cancel_mono t.left).mp
  exact congrArg (fun a : T ⟶ P.variety => a.left)
    ((Category.assoc t s t).trans (fix.trans (Category.id_comp t).symm))

#print axioms sectionTwelveRationalSplitN7
end Q484.Curve