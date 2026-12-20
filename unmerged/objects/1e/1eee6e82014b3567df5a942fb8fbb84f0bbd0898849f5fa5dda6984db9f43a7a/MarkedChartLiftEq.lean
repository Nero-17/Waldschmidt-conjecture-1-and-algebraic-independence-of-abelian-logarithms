import Q484.HeightFull.MarkedOrbitLift
import Q484.HeightComplex.VectorChartData
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {L I : Type} [Field L] [NumberField L] [Fintype I] [LinearOrder I] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (s : ∀ i, standardObject A e i ⟶ E.total)
open Q484.Height Q484.Crystal Q484.Height.MarkedProjectionData
variable {F : Type} [Field F] [Algebra L F] [CharZero F]
  {G : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G]
  (v : I → (G ⟶ E.total)) [∀ i, IsMonHom (v i)]
  {N d : ℕ} [NeZero N]
  (β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)

theorem markedChartLift_eq (z : schemePoints G (Over.mk (fieldSpecMap L F)))
    (w : Col I (PairIndex I) → ZMod N) :
    chartVectorLifts E v (𝟙 A.variety) e s N z (orbitPurePoint β w) =
    combined (fun i => mapFieldPoints (v i) z) (orbitPurePoint (markedVectorBasis E e F β) w) := by
  funext i
  cases i with
  | inl i => rfl
  | inr a =>
    apply chartLift_eq E e s (NeZero.ne N)
    · change E.project _ (orbitPurePoint _ w a.1 a.2) =
        mapFieldPoints (𝟙 A.variety) (orbitPurePoint β w a.1 a.2)
      rw [markedVectorLiftPure]
      exact congrArg Additive.ofMul (Category.comp_id _).symm
    · exact (Subtype.property ((markedVectorBasis E e F β).symm _))

#print axioms markedChartLift_eq
end Q484.HeightFull
