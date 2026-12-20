import Q484.HeightFull.ActionRankLocalizeLimit

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

-- The diagonal square is the group-object argument of Stacks, Tag 047G.
-- Adapted from StacksFrontier.AlgebraicGeometry.GroupScheme.Subgroups.Separation.
universe v u
private theorem descendDiagSquare {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    (G : C) [GrpObj G] :
    IsPullback (lift (𝟙 G) (𝟙 G)) (toUnit G)
      (lift (fst G G ≫ ι[G]) (snd G G) ≫ μ[G]) η[G] := by
  have comm : lift (𝟙 G) (𝟙 G) ≫
      (lift (fst G G ≫ ι[G]) (snd G G) ≫ μ[G]) = toUnit G ≫ η[G] := by
    simp [← Category.assoc, comp_lift, one_eq_one]
  refine ⟨⟨comm⟩, ⟨PullbackCone.IsLimit.mk comm (fun s => s.fst ≫ fst G G) ?_ ?_ ?_⟩⟩
  · intro s
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, lift_snd, Category.comp_id]
      have h := s.condition
      rw [← Category.assoc, comp_lift] at h
      exact inv_mul_eq_one.mp (by simpa [Hom.inv_def, Hom.mul_def,
        one_eq_one] using h)
  · exact fun s => Subsingleton.elim _ _
  · intro s m h₁ _
    simpa using congr($h₁ ≫ fst G G)

variable {S : Scheme.{0}} {T X Y : Over S}

private theorem descendSection [IsSeparated T.hom] (s : Over.mk (𝟙 S) ⟶ T) :
    IsClosedImmersion s.left := by
  have : IsClosedImmersion (s.left ≫ T.hom) := by
    rw [Over.w]
    exact inferInstanceAs (IsClosedImmersion (𝟙 S))
  exact IsClosedImmersion.of_comp _ T.hom

theorem descendSeparated [GrpObj X] [GrpObj Y] [IsSeparated T.hom] [IsSeparated Y.hom]
    (π : X ⟶ Y) [IsMonHom π] (incl : T ⟶ X) (base : T ⟶ Over.mk (𝟙 S))
    (ker : IsPullback incl base π 1) : IsSeparated X.hom := by
  have hi : IsClosedImmersion incl.left :=
    MorphismProperty.of_isPullback (ker.map (Over.forget S)).flip
      (descendSection (1 : Over.mk (𝟙 S) ⟶ Y))
  let s := ker.lift (1 : Over.mk (𝟙 S) ⟶ X) (𝟙 _) (by rw [MonObj.one_comp, Category.id_comp])
  have hs : s ≫ incl = (1 : Over.mk (𝟙 S) ⟶ X) := ker.lift_fst _ _ _
  have hc : IsClosedImmersion (η[X]).left := by
    rw [MonObj.one_eq_one]
    change IsClosedImmersion (1 : Over.mk (𝟙 S) ⟶ X).left
    rw [← hs]
    have := descendSection s
    exact inferInstanceAs (IsClosedImmersion (s.left ≫ incl.left))
  rw [isSeparated_iff]
  have square := ((descendDiagSquare X).map (Over.forget S)).flip
  have closed : IsClosedImmersion ((Over.forget S).map (lift (𝟙 X) (𝟙 X))) :=
    MorphismProperty.of_isPullback square hc
  exact closed

#print axioms descendSeparated
end Q484.HeightFull


