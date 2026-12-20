import Q484.HeightFull.ActionRankStandard

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Height Q484.JointCrystal CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Milne, Abelian Varieties, Proposition 20.7, on a noetherian affine base. -/
def ActionRankMilneMultiplication : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R]
    (Y : Over (Spec (.of R))) [GrpObj Y] [IsCommMonObj Y]
    [IsProper Y.hom] [Smooth Y.hom] [GeometricallyConnected Y.hom]
    (N : ℕ), 0 < N → IsFinite (modelMultiply Y N).left ∧
      Flat (modelMultiply Y N).left ∧ Surjective (modelMultiply Y N).left ∧
      (IsUnit (N : R) → Etale (modelMultiply Y N).left)

theorem actionRankMilneMultiply (multiply : ActionRankMilneMultiplication) :
    ActionRankMultiplication := by
  intro R _ _ _ Y _ _ _ _ _ N hn
  refine ⟨(multiply R Y N (Nat.pos_of_ne_zero hn)).1, ?_⟩
  have hu : IsUnit (N : Localization.Away (N : R)) := by
    simpa only [map_natCast] using
      (IsLocalization.Away.algebraMap_isUnit (N : R) (S := Localization.Away (N : R)))
  haveI : IsProper ((Over.pullback (invertMultiply R N)).obj Y).hom := by
    change IsProper (pullback.snd Y.hom (invertMultiply R N))
    infer_instance
  haveI : Smooth ((Over.pullback (invertMultiply R N)).obj Y).hom := by
    change Smooth (pullback.snd Y.hom (invertMultiply R N))
    infer_instance
  haveI : GeometricallyConnected ((Over.pullback (invertMultiply R N)).obj Y).hom := by
    change GeometricallyConnected (pullback.snd Y.hom (invertMultiply R N))
    infer_instance
  exact (multiply (Localization.Away (N : R))
    ((Over.pullback (invertMultiply R N)).obj Y) N (Nat.pos_of_ne_zero hn)).2.2.2 hu

#print axioms actionRankMilneMultiply
end Q484.HeightFull


