import Q484.HeightFull.ChosenTowerLabel
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
noncomputable section
variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L} (E : VectorExtension A)
    (F : Type) [Field F] [Algebra L F] (N : ℕ)

def chosenTowerPhi : killedBy N (E.ambientPoints F) →+ A.pointsOver F :=
  (E.project (Over.mk (fieldSpecMap L F))).comp (killedBy N (E.ambientPoints F)).subtype

variable (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    [CharZero F] [NeZero N]

include e in
theorem chosenTowerPhiInj : Function.Injective (chosenTowerPhi E F N) := by
  intro x y h
  exact (markedTorsionBijective E e F N (NeZero.pos N)).1 (Subtype.ext h)

include e in
theorem chosenTowerPhiTorsion : Function.Injective (torsionProjection N (chosenTowerPhi E F N)) := by
  intro x y h
  exact Subtype.ext (chosenTowerPhiInj E F N e (congrArg Subtype.val h))

variable [Algebra L ℂ] (β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)

theorem chosenTowerPhiBeta (v : ZMod N × ZMod N) :
    chosenTowerPhi E F N ((chosenTowerLabel E e β).symm v).val = (β.symm v).val :=
  chosenTowerLabel_spec E e β v

theorem chosenTowerPhiLabel (x : killedBy N (killedBy N (E.ambientPoints F))) :
    β (torsionProjection N (chosenTowerPhi E F N) x) = chosenTowerLabel E e β x := rfl

#print axioms chosenTowerPhiInj
#print axioms chosenTowerPhiTorsion
#print axioms chosenTowerPhiBeta
#print axioms chosenTowerPhiLabel
end
end Q484.HeightFull
