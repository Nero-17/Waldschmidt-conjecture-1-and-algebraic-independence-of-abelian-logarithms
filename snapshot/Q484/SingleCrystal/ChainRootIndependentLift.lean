import Q484.SingleCrystal.ChainRootGroundVector
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.JointCrystal.ManyNodeVectorModel
open Q484.Geometry Q484.AddSection Q484.AddGraph Q484.HeightFull Q484.Height
open Q484.Height.MarkedProjection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
theorem chainRootIndependentLift {K I : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (M : ManyNodeVectorModel K) {g₂ : K} (D : MarkedArchClassical M.E M.e M.s M.c g₂)
    (a : I → M.A.points) (ind : LinearIndependent ℤ a) :
    ∃ (R : I → M.E.points) (z t : I → ℂ),
      LinearIndependent ℤ (fun i => M.E.project _ (R i)) ∧
      (∀ i, addOrderOf (M.E.project _ (R i)) = 0) ∧
      (∀ i, a i = M.E.project _ (R i)) ∧
      ∀ i, restrictPoints M.E.total (fieldPointArrow K ℂ) (R i) = D.expV (z i,t i) := by
  have ord (i : I) : addOrderOf (a i) = 0 := by
    have hz : addOrderOf (a i) • a i = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd_rfl
    apply Int.ofNat_injective
    exact (linearIndependent_iff'.mp ind) {i} (fun _ => (addOrderOf (a i) : ℤ))
      (by simpa only [Finset.sum_singleton,natCast_zsmul] using hz) i (by simp)
  obtain ⟨R,z,t,ho,eq,initial⟩ := M.chainRootGroundVector D a ord
  refine ⟨R,z,t,?_,ho,eq,initial⟩
  have h : a = fun i => M.E.project _ (R i) := funext eq
  exact h ▸ ind
#print axioms chainRootIndependentLift
end Q484.JointCrystal.ManyNodeVectorModel
