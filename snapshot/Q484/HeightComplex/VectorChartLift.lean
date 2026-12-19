import Q484.HeightComplex.VectorLiftData
namespace Q484.Height.MarkedProjectionData
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {L F I R : Type} [Field L] [Field F] [Algebra L F] [CharZero F]
    {A : AbelianVariety L} (E : VectorExtension A) {N : ℕ}
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)

theorem chartLift_map (g : F ≃ₐ[L] F) (x : A.pointsOver F)
    (hx : x.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2)
    (hg : (g • x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2) :
    sectionValueAt E e s 2 (g • x) hg = g • sectionValueAt E e s 2 x hx := by
  have h : chartPull (ambientEval _ (g • x).toMul hg) =
      galoisArrow g ≫ chartPull (ambientEval _ x.toMul hx) := by
    apply standardMap_cancel A e 2
    rw [chartPoint_eq,Category.assoc,chartPoint_eq]
    rfl
  apply Additive.toMul.injective
  change chartPull (ambientEval _ (g • x).toMul hg) ≫ s 2 =
    galoisArrow g ≫ chartPull (ambientEval _ x.toMul hx) ≫ s 2
  rw [h,Category.assoc]

def chartLift (N : ℕ) (x : A.pointsOver F) : E.ambientPoints F :=
  if E.project _ (pureVectorLift E N x) = x then pureVectorLift E N x
  else if h : x.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2 then
    sectionValueAt E e s 2 x h else 0

theorem chartLift_project (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (N : ℕ) (x : A.pointsOver F) (hx : x.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2) :
    E.project _ (chartLift E e s N x) = x := by
  unfold chartLift
  by_cases h : E.project _ (pureVectorLift E N x) = x
  · rw [if_pos h,h]
  · rw [if_neg h,dif_pos hx, sectionValueAt_project E e s hs]

theorem chartLift_eq (hN : N ≠ 0) (x : A.pointsOver F) (y : E.ambientPoints F)
    (hp : E.project _ y = x) (hy : N • y = 0) : chartLift E e s N x = y := by
  rw [chartLift,pureVectorLift_eq E hN x y hp hy,if_pos hp]

theorem chartLift_natural (hN : N ≠ 0) (g : F ≃ₐ[L] F) (x : A.pointsOver F) :
    chartLift E e s N (g • x) = g • chartLift E e s N x := by
  have hp (y : E.ambientPoints F) : E.project _ (g • y) = g • E.project _ y :=
    congrArg Additive.ofMul (Category.assoc (galoisArrow g) y.toMul E.projection)
  have hc : (g • x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2 ↔
      x.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2 :=
    change_mem g.toAlgHom _ x.toMul
  unfold chartLift
  have hi (u v : A.pointsOver F) : g • u = g • v ↔ u = v :=
    (DistribMulAction.toAddEquiv (A.pointsOver F) g).injective.eq_iff
  rw [pureVectorLift_map E hN, hp]
  by_cases he : E.project _ (pureVectorLift E N x) = x
  · rw [if_pos ((hi _ _).mpr he), if_pos he]
  · rw [if_neg (mt (hi _ _).mp he), if_neg he]
    by_cases h : x.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2
    · rw [dif_pos (hc.mpr h),dif_pos h]
      exact chartLift_map E e s g x h _
    · rw [dif_neg (mt hc.mp h),dif_neg h,smul_zero]

#print axioms chartLift_natural
end
end Q484.Height.MarkedProjectionData
