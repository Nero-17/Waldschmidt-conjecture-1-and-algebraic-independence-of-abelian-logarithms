import Q484.HeightFull.VectorOddSection
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection MvPolynomial
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]

/-- Homogeneous inversion [X:Y:Z] ↦ [X:−Y−a₁X−a₃Z:Z]. -/
noncomputable def longInverseCoordinate (a₁ a₃ : K) : Fin 3 → MvPolynomial (Fin 3) K :=
  ![X 0, -X 1 - C a₁ * X 0 - C a₃ * X 2, X 2]

variable (a₁ a₃ : K)
    (hinv : ∀ k : Fin 3, ((𝟙 A.variety)⁻¹).left ⁻¹ᵁ (e ⁻¹ᵁ U K k) =
      e ⁻¹ᵁ Proj.basicOpen (grading (Fin 3) K) (longInverseCoordinate a₁ a₃ k))

include hinv in
theorem vectorStandardInverse :
    ∃ j : standardObject A e 2 ⟶ standardObject A e 2,
      j ≫ standardMap A e 2 = (standardMap A e 2)⁻¹ := by
  let f := standardMap A e 2
  have hf : f ≫ (𝟙 A.variety)⁻¹ = f⁻¹ := by
    have h := map_neg (restrictPoints A.variety f) (Additive.ofMul (𝟙 A.variety))
    change Additive.ofMul (f ≫ (𝟙 A.variety)⁻¹) = Additive.ofMul (f ≫ 𝟙 A.variety)⁻¹ at h
    rw [Category.comp_id] at h
    exact Additive.ofMul.injective h
  have hU := (affine_U K 2).preimage e
  have hr : Set.range (f⁻¹).left ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec,← hf]
    rintro _ ⟨x,rfl⟩
    change f.left x ∈ ((𝟙 A.variety)⁻¹).left ⁻¹ᵁ (e ⁻¹ᵁ U K 2)
    rw [hinv]
    change hU.fromSpec x ∈ e ⁻¹ᵁ U K 2
    exact hU.range_fromSpec.subset ⟨x,rfl⟩
  let j := IsOpenImmersion.lift hU.fromSpec (f⁻¹).left hr
  have hj : j ≫ f.left = (f⁻¹).left := IsOpenImmersion.lift_fac _ _ _
  have hw : j ≫ (standardObject A e 2).hom = (standardObject A e 2).hom := by
    calc
      _ = j ≫ f.left ≫ A.variety.hom := by rw [Over.w f]
      _ = _ := by rw [← Category.assoc,hj,Over.w]
  exact ⟨Over.homMk j hw,Over.OverMorphism.ext hj⟩

include hinv in
theorem longOddSection [CharZero K] (E : VectorExtension A) :
    ∃ (j : standardObject A e 2 ⟶ standardObject A e 2)
      (s : ∀ k, standardObject A e k ⟶ E.total),
      j ≫ standardMap A e 2 = (standardMap A e 2)⁻¹ ∧
      (∀ k, s k ≫ E.projection = standardMap A e k) ∧ j ≫ s 2 = (s 2)⁻¹ := by
  obtain ⟨j,hj⟩ := vectorStandardInverse e a₁ a₃ hinv
  obtain ⟨s,hs,ho⟩ := standardOddSection E e 2 j hj
  exact ⟨j,s,hj,hs,ho⟩

#print axioms longOddSection
end Q484.HeightFull
