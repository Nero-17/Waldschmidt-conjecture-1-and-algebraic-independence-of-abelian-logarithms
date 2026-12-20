import Q484.HeightFull.ActualAffineCoordinatePowers
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem actualAffineCoordinateSmoothTensor {S : Scheme.{0}} {X Y U V : Over S}
    (f : X ⟶ Y) (g : U ⟶ V) [hf : Smooth f.left] [hg : Smooth g.left] :
    Smooth (f ⊗ₘ g).left := by
  have h₁ : IsPullback (f ▷ U).left (pullback.fst X.hom U.hom)
      (pullback.fst Y.hom U.hom) f.left := by
    refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback Y.hom U.hom).flip
    · have h : (f ▷ U).left ≫ pullback.snd Y.hom U.hom = pullback.snd X.hom U.hom :=
        congrArg (fun a : X ⊗ U ⟶ U => a.left) (show (f ▷ U) ≫ snd Y U = snd X U by simp)
      rw [h, Over.w]
      exact (IsPullback.of_hasPullback X.hom U.hom).flip
    · exact congrArg (fun a : X ⊗ U ⟶ Y => a.left)
        (show (f ▷ U) ≫ fst Y U = fst X U ≫ f by simp)
  have h₂ : IsPullback (Y ◁ g).left (pullback.snd Y.hom U.hom)
      (pullback.snd Y.hom V.hom) g.left := by
    refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback Y.hom V.hom)
    · have h : (Y ◁ g).left ≫ pullback.fst Y.hom V.hom = pullback.fst Y.hom U.hom :=
        congrArg (fun a : Y ⊗ U ⟶ Y => a.left) (show (Y ◁ g) ≫ fst Y V = fst Y U by simp)
      rw [h, Over.w]
      exact IsPullback.of_hasPullback Y.hom U.hom
    · exact congrArg (fun a : Y ⊗ U ⟶ V => a.left)
        (show (Y ◁ g) ≫ snd Y V = snd Y U ≫ g by simp)
  haveI : Smooth (f ▷ U).left := MorphismProperty.of_isPullback (P := @Smooth) h₁.flip hf
  haveI : Smooth (Y ◁ g).left := MorphismProperty.of_isPullback (P := @Smooth) h₂.flip hg
  rw [MonoidalCategory.tensorHom_def]
  change Smooth ((f ▷ U).left ≫ (Y ◁ g).left)
  infer_instance

#print axioms actualAffineCoordinateSmoothTensor
end Q484.HeightFull
