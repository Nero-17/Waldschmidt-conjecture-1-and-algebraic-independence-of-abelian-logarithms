import Q484.HeightComplex.MarkedSelfArchBase
import Q484.AddSection.Vector
import Q484.AddSection.StandardPoint
import Q484.Signed.CMPointFree
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.HeightFull Q484.Signed
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

theorem rankArchJointVector {L I : Type} [Field L] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    {g₂ g₃ : L} (φ₀ : A.points →+ (markedShort g₂ g₃).Point) (sur : Function.Surjective φ₀)
    (points : I → (markedShort g₂ g₃).Point) (ind : LinearIndependent ℤ points)
    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : (markedSelfEquiv A.variety z).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U L 2,
        pivotRatios e 2 (markedSelfEquiv A.variety z) hy = ![x,y,1]) :
    ∃ (a : I → A.points) (R : I → E.points),
      (∀ i, φ₀ (a i) = points i) ∧ (∀ i, E.project _ (R i) = a i) ∧
      ∀ i, ∃ hy : (markedSelfEquiv A.variety (a i)).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U L 2,
        markedSelfEquiv E.total (R i) = sectionValueAt E e s 2 (markedSelfEquiv A.variety (a i)) hy ∧
        vectorAt E (markedSelfEquiv E.total (R i))
          (sectionValueAt E e s 2 (markedSelfEquiv A.variety (a i)) hy) = 0 := by
  choose a ha using fun i => sur (points i)
  have hm (i : I) : (markedSelfEquiv A.variety (a i)).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U L 2 := by
    cases eq : points i with
    | zero => exact (ind.ne_zero i eq).elim
    | some x y h => exact (compat₀ _ x y h ((ha i).trans eq)).choose
  let R (i : I) := (markedSelfEquiv E.total).symm
    (sectionValueAt E e s 2 (markedSelfEquiv A.variety (a i)) (hm i))
  have hr (i : I) : markedSelfEquiv E.total (R i) =
      sectionValueAt E e s 2 (markedSelfEquiv A.variety (a i)) (hm i) :=
    (markedSelfEquiv E.total).apply_symm_apply _
  refine ⟨a,R,ha,?_,?_⟩
  · intro i
    apply (markedSelfEquiv A.variety).injective
    have he : markedSelfEquiv A.variety (E.project _ (R i)) =
        E.project _ (markedSelfEquiv E.total (R i)) := by
      apply Additive.toMul.injective
      exact (Category.assoc (fieldPointArrow L L) (R i).toMul E.projection).symm
    rw [he,hr,sectionValueAt_project E e s hs]
  · intro i
    exact ⟨hm i,hr i,by rw [hr,vectorAt_self]⟩

#print axioms rankArchJointVector
end Q484.Height
