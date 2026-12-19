import Q484.Rank.D11GroupCancel23

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

set_option maxHeartbeats 1800000 in
theorem d11GroupSources23 {K : Type} [Field K]
    {X A : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]
    (i : X ⟶ A) [IsClosedImmersion i.left]
    [LocallyOfFiniteType X.hom] [Flat X.hom] [GeometricallyReduced X.hom]
    (hu : Set.range (1 : 𝟙_ (Over (Spec (.of K))) ⟶ A).left ⊆ Set.range i.left)
    (hi : Set.range (i⁻¹).left ⊆ Set.range i.left)
    (hm : Set.range ((fst X X ≫ i) * (snd X X ≫ i)).left ⊆ Set.range i.left) :
    ∃ (_ : GrpObj X) (_ : IsCommMonObj X), IsMonHom i := by
  have hbase : AlgebraicGeometry.IsReduced (Spec (.of K)) :=
    (affine_isReduced_iff _).mpr (inferInstanceAs (_root_.IsReduced K))
  have hunit : AlgebraicGeometry.IsReduced (𝟙_ (Over (Spec (.of K)))).left :=
    hbase
  have hx : AlgebraicGeometry.IsReduced X.left := by
    obtain ⟨h⟩ := (inferInstance : GeometricallyReduced X.hom)
    exact h (𝟙 (Spec (.of K))) (𝟙 X.left) X.hom (IsPullback.of_horiz_isIso ⟨by simp⟩)
  have hn := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hprod : AlgebraicGeometry.IsReduced (X ⊗ X).left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (pullback X.hom X.hom))
  exact d11GroupCancel23 i hu hi hm

#print axioms d11GroupSources23
end Q484.Rank
