import Q484.SingleCrystal.ChainRootAxisInitial
import Q484.HeightFull.MarkedTorsion
namespace Q484.JointCrystal.ManyNodeVectorModel
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.Height Q484.HeightGrid
open scoped CategoryTheory.MonObj Classical
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency false
variable {K I : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (M : ManyNodeVectorModel K) {g₂ : K} (D : MarkedArchClassical M.E M.e M.s M.c g₂)
include D in
theorem chainRootGroundVector
    (a : I → schemePoints M.A.variety (Over.mk (𝟙 (Spec (.of K)))))
    (ord : ∀ i, addOrderOf (a i) = 0) :
    ∃ (R : I → M.E.points) (z t : I → ℂ),
      (∀ i, addOrderOf (M.E.project _ (R i)) = 0) ∧
      (∀ i, a i = M.E.project _ (R i)) ∧
      ∀ i, restrictPoints M.E.total (fieldPointArrow K ℂ) (R i) = D.expV (z i,t i) := by
  have sur : Function.Surjective (M.E.project (Over.mk (𝟙 (Spec (.of K))))) := by
    have h := markedProjectSurjective M.E M.e K
    have eq : fieldSpecMap K K = 𝟙 (Spec (.of K)) := by
      change Spec.map (𝟙 (CommRingCat.of K)) = _
      rw [Spec.map_id]
    rw [eq] at h
    exact h
  choose R hR using fun i => sur (a i)
  obtain ⟨z,t,initial,_⟩ := M.chainRootAxisInitial D R
  exact ⟨R,z,t,fun i => (congrArg addOrderOf (hR i)).trans (ord i),fun i => (hR i).symm,initial⟩

#print axioms chainRootGroundVector
end Q484.JointCrystal.ManyNodeVectorModel
