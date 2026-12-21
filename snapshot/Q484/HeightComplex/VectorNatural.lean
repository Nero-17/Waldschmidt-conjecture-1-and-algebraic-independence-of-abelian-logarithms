import Q484.HeightFull.MarkedCoordinateData

namespace Q484.Height.MarkedProjectionData
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {L F I R : Type} [Field L] [Field F] [Algebra L F] [CharZero F]
    {A : AbelianVariety L} (E : VectorExtension A) {N : ℕ}

theorem vectorLiftUnique (hN : N ≠ 0) (x y : E.ambientPoints F)
    (hp : E.project _ x = E.project _ y) (hn : N • x = N • y) : x = y := by
  have hv := vectorAt_spec E x y hp
  have hz : N • vectorAt E x y = 0 := by
    apply ambientKernel_injective E
    rw [map_nsmul,hv,smul_sub,hn,sub_self,map_zero]
  have hv' : vectorAt E x y = 0 := by
    funext i
    have hi := congrFun hz i
    change N • vectorAt E x y i = (0:F) at hi
    rw [nsmul_eq_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr hN)
  rw [hv',map_zero] at hv
  exact sub_eq_zero.mp hv.symm

def pureVectorLift (N : ℕ) (x : A.pointsOver F) : E.ambientPoints F :=
  if h : ∃ y : E.ambientPoints F, E.project _ y = x ∧ N • y = 0 then h.choose else 0

theorem pureVectorLift_eq (hN : N ≠ 0) (x : A.pointsOver F) (y : E.ambientPoints F)
    (hp : E.project _ y = x) (hy : N • y = 0) : pureVectorLift E N x = y := by
  have h : ∃ z : E.ambientPoints F, E.project _ z = x ∧ N • z = 0 := ⟨y,hp,hy⟩
  rw [pureVectorLift,dif_pos h]
  exact vectorLiftUnique E hN _ _ (h.choose_spec.1.trans hp.symm) (h.choose_spec.2.trans hy.symm)

theorem pureVectorLift_map (hN : N ≠ 0) (g : F ≃ₐ[L] F) (x : A.pointsOver F) :
    pureVectorLift E N (g • x) = g • pureVectorLift E N x := by
  have step (σ : F ≃ₐ[L] F) (p : A.pointsOver F) (y : E.ambientPoints F)
      (hp : E.project _ y = p) (hy : N • y = 0) :
      E.project _ (σ • y) = σ • p ∧ N • (σ • y) = 0 := by
    constructor
    · rw [← hp]
      exact congrArg Additive.ofMul (Category.assoc (galoisArrow σ) y.toMul E.projection)
    · rw [← smul_comm,hy,smul_zero]
  by_cases h : ∃ y : E.ambientPoints F, E.project _ y = x ∧ N • y = 0
  · obtain ⟨y,hp,hy⟩ := h
    rw [pureVectorLift_eq E hN x y hp hy]
    exact pureVectorLift_eq E hN _ _ (step g x y hp hy).1 (step g x y hp hy).2
  · have h' : ¬∃ y : E.ambientPoints F, E.project _ y = g • x ∧ N • y = 0 := by
      rintro ⟨y,hp,hy⟩
      obtain ⟨ha,hb⟩ := step g⁻¹ _ y hp hy
      exact h ⟨_,by simpa using ha,hb⟩
    rw [pureVectorLift,dif_neg h',pureVectorLift,dif_neg h,smul_zero]

#print axioms pureVectorLift_map
end
end Q484.Height.MarkedProjectionData
