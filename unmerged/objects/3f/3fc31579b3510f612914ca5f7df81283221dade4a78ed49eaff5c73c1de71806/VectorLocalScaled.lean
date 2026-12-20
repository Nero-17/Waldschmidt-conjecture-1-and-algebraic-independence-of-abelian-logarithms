import Q484.HeightFull.VectorLocalUniform
import Q484.HeightFull.VectorScaledSection
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

/-- Choose the regular function over K before choosing any complex embedding. -/
theorem vectorLocalScaled {K : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) (deg : E.degree = 1)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (c : Fin E.degree → K) (t : ∀ k, standardObject A e k ⟶ E.total)
    (hc : c ≠ 0) (ht : ∀ k, t k ≫ E.projection = standardMap A e k)
    (k : Fin E.degree) :
    let V := E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K 2)
    ∃ b₀ : Γ(E.total.left,V),
      (∀ (F : Type) [Field F] [Algebra K F] (x : E.ambientPoints F)
        (hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2),
        ambientEval V x.toMul hy b₀ =
          vectorAt E x (sectionValueAt E e t 2 (E.project _ x) hy) k / algebraMap K F (c k) ∧
        x = sectionValueAt E e t 2 (E.project _ x) hy +
          E.ambientKernel F (fun j => algebraMap K F (c j) * ambientEval V x.toMul hy b₀)) ∧
      ∀ [Algebra K ℂ] (l : ℂ →+ A.pointsOver ℂ) (ζ : ℂ → ℂ)
        (expV : (ℂ × ℂ) →+ E.ambientPoints ℂ),
      (∀ z w, E.project _ (expV (z,w)) = l z) →
      (∀ z w, l z ≠ 0 → expV (z,w + ζ z) = vectorLocalAtZero E e t (l z) +
        vectorPairMap E (algebraMap K ℂ) c w) →
      ∀ z w, l z ≠ 0 →
      ∀ hy : (E.project _ (expV (z,w))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2,
        ambientEval V (expV (z,w)).toMul hy b₀ = w - ζ z := by
  intro V
  obtain ⟨b₀,val,recov⟩ := vectorScaledSection E deg e t ht 2 c hc k
  refine ⟨b₀,val,?_⟩
  intro _ l ζ expV proj chart z w hz hy
  have h := chart z (w - ζ z) hz
  rw [sub_add_cancel] at h
  have he : vectorLocalAtZero E e t (l z) =
      sectionValueAt E e t 2 (E.project _ (expV (z,w))) hy := by
    rw [vectorLocalAtZero_ne E e t _ hz,← proj z w]
    exact dif_pos hy
  rw [he] at h
  exact (vectorPairScale E (algebraMap K ℂ) c deg hc).1
    (add_left_cancel ((recov (expV (z,w)) hy).symm.trans h))

#print axioms vectorLocalScaled
end Q484.HeightFull
