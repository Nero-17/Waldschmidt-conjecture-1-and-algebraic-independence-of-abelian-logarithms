import Q484.Curve.SectionTwelveFourDescent
import Q484.Rank.OverDense
import Q484.HeightFull.DescendLift

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Q484.HeightFull
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem sectionTwelveFourFactorFiniteN7 {X Y Z : Scheme.{0}} (f : X ⟶ Y) (t : Y ⟶ Z)
    [Mono t] (hf : IsFinite (f ≫ t)) : IsFinite f := by
  have sq : IsPullback f (𝟙 X) t (f ≫ t) := by
    have w : f ≫ t = 𝟙 X ≫ (f ≫ t) := (Category.id_comp _).symm
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w (fun c => c.snd) ?_
      (fun c => Category.comp_id _) ?_)
    · intro c
      apply (cancel_mono t).mp
      rw [Category.assoc, c.condition]
    · intro c m _ hm
      simpa only [Category.comp_id] using hm
  exact MorphismProperty.of_isPullback (P := @IsFinite) sq.flip hf

theorem sectionTwelveFourIsogenyN7 (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
    {Z T P : Over (Spec (.of ℚ))} [LocallyOfFiniteType T.hom]
    [LocallyOfFiniteType Z.hom] [AlgebraicGeometry.IsReduced Z.left]
    (i : Z ⟶ P) [IsFinite i.left] (t : T ⟶ P) [IsClosedImmersion t.left]
    (image : ∀ y : Over.mk (fieldSpecMap ℚ F) ⟶ P,
      (∃ x, x ≫ i = y) ↔ ∃ z, z ≫ t = y) :
    ∃ f : Z ⟶ T, f ≫ t = i ∧ IsFinite f.left ∧ Surjective f.left := by
  obtain ⟨f,hf⟩ := descendLift F t i (fun x => (image _).mp ⟨x,rfl⟩)
  have fin : IsFinite f.left := by
    apply sectionTwelveFourFactorFiniteN7 f.left t.left
    change IsFinite (f ≫ t).left
    rw [hf]
    infer_instance
  refine ⟨f,hf,fin,?_⟩
  have sub : Set.range (fun y : Over.mk (fieldSpecMap ℚ F) ⟶ T =>
      y.left (⊥ : PrimeSpectrum F)) ⊆ Set.range f.left := by
    rintro _ ⟨y,rfl⟩
    obtain ⟨x,hx⟩ := (image _).mpr ⟨y,rfl⟩
    refine ⟨x.left (⊥ : PrimeSpectrum F),?_⟩
    apply t.left.isClosedEmbedding.injective
    exact congrArg (fun u : Over.mk (fieldSpecMap ℚ F) ⟶ P => u.left (⊥ : PrimeSpectrum F))
      (show (x ≫ f) ≫ t = y ≫ t by rw [Category.assoc,hf,hx])
  exact ⟨fun y => closure_minimal sub f.left.isClosedMap.isClosed_range (over_dense F T y)⟩

#print axioms sectionTwelveFourIsogenyN7
end Q484.Curve