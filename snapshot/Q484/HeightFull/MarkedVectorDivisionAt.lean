import Q484.HeightFull.MarkedDivisionRow
import Q484.HeightFull.MarkedCombinedDivision
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {L I : Type} [Field L] [NumberField L] [LinearOrder I] [Fintype I] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U L 2) ≤ V)
    (b₀ : Γ(E.total.left,V)) (R : I → E.points)



open Real WeierstrassCurve.Affine
variable {K : I → Type} [∀ i, Fintype (K i)]


open Q484.Height Q484.Crystal
open Q484.Height.MarkedProjection
variable {Z W : Type} [AddCommGroup Z] [AddCommGroup W] {N d : ℕ} [NeZero N]

theorem markedVectorDivisionAt (idx : Fin d ≃ Col I (PairIndex I))
    (Q : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β : killedBy N W ≃+ ZMod N × ZMod N) (F : Type) [Field F] [Algebra L F]
    (p : Z →+ (I → E.ambientPoints F)) (t : W →+ E.ambientPoints F)
    (hR : ∀ i, p (N • Q) i = restrictPoints E.total (fieldPointArrow L F) (R i))
    (z : Fin d → ZMod N) :
    ∀ i, N • orbitShiftActual idx Q basis β p t z i = (z (idx.symm .scalar)).val •
      restrictPoints E.total (fieldPointArrow L F) (combined R (fun _ _ => 0) i) := by
  rintro (i|w)
  · rw [orbitShiftActual_marked_mul, hR]
    rfl
  · rw [orbitShiftActual_pure_mul]
    change 0 = _ • restrictPoints E.total (fieldPointArrow L F) 0
    rw [map_zero,smul_zero]

#print axioms markedVectorDivisionAt
end Q484.HeightFull
