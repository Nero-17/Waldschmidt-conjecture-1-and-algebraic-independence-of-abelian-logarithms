import Q484.HeightFull.MarkedArchChange
import Q484.Division.Lift

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange
open Q484.Height.MarkedProjectionData
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true

variable {L F I : Type} [Field L] [Field F] [Algebra L F]
    {A : AbelianVariety L} (E : VectorExtension A)
    {G : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G]
    (liftV : I → (G ⟶ E.total)) [∀ i, IsMonHom (liftV i)]
    {R : I → E.points} (Rstar : schemePoints G (fieldSource L))
    (hR : ∀ i, markedGroundMap (liftV i) Rstar = R i)
    {N : ℕ} (Q : schemePoints G (Over.mk (fieldSpecMap L F)))
    (div : N • Q = restrictPoints G (fieldPointArrow L F) Rstar)

include hR div in
theorem markedArchRefBase :
    let p := AddMonoidHom.pi (fun i => mapFieldPoints (L:=F) (liftV i))
    let base : schemePoints G (Over.mk (fieldSpecMap L F)) →+ (I → A.pointsOver F) := {
      toFun := fun z i => E.project _ (p z i)
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp }
    ∀ i, base (N • Q) i = restrictPoints A.variety (fieldPointArrow L F) (E.project _ (R i)) := by
  intro p base i
  change E.project _ (mapFieldPoints (liftV i) (N • Q)) = _
  rw [div,← markedOrbitNatural F (liftV i) Rstar,hR,Q484.Division.project_restrict]

include hR div in
theorem markedArchRefBaseChange [Algebra L ℂ] (τ : F →ₐ[L] ℂ) :
    let p := AddMonoidHom.pi (fun i => mapFieldPoints (L:=F) (liftV i))
    let base : schemePoints G (Over.mk (fieldSpecMap L F)) →+ (I → A.pointsOver F) := {
      toFun := fun z i => E.project _ (p z i)
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp }
    ∀ i, restrictPoints A.variety (changeArrow τ) (base (N • Q) i) =
      restrictPoints A.variety (fieldPointArrow L ℂ) (E.project _ (R i)) := by
  intro p base i
  exact (congrArg (restrictPoints A.variety (changeArrow τ))
    (markedArchRefBase E liftV Rstar hR Q div i)).trans (markedArchIncl A.variety τ _)

#print axioms markedArchRefBase
#print axioms markedArchRefBaseChange
end Q484.HeightFull
