import Q484.HeightFull.VectorStandardInverse
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection MvPolynomial
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]

variable (hinv : ∀ k : Fin 3, ((𝟙 A.variety)⁻¹).left ⁻¹ᵁ (e ⁻¹ᵁ U K k) =
      e ⁻¹ᵁ Proj.basicOpen (grading (Fin 3) K) (longInverseCoordinate 0 0 k))
include hinv

theorem vectorInverseStable (k : Fin 3) :
    ((𝟙 A.variety)⁻¹).left ⁻¹ᵁ (e ⁻¹ᵁ U K k) = e ⁻¹ᵁ U K k := by
  rw [hinv]
  fin_cases k
  · rfl
  · have eq : longInverseCoordinate (0 : K) 0 1 = -X 1 := by
      simp [longInverseCoordinate]
    change e ⁻¹ᵁ Proj.basicOpen _ (longInverseCoordinate 0 0 1) = e ⁻¹ᵁ U K 1
    rw [eq]
    ext x
    change -X 1 ∉ (e x).asHomogeneousIdeal.toIdeal ↔ X 1 ∉ (e x).asHomogeneousIdeal.toIdeal
    apply not_congr
    constructor
    · intro h
      simpa only [neg_neg] using (e x).asHomogeneousIdeal.toIdeal.neg_mem h
    · exact fun h => (e x).asHomogeneousIdeal.toIdeal.neg_mem h
  · rfl

theorem vectorInverseCharts (k : Fin 3) :
    ∃ j : standardObject A e k ⟶ standardObject A e k,
      j ≫ standardMap A e k = (standardMap A e k)⁻¹ := by
  let f := standardMap A e k
  have hf : f ≫ (𝟙 A.variety)⁻¹ = f⁻¹ := by
    have h := map_neg (restrictPoints A.variety f) (Additive.ofMul (𝟙 A.variety))
    change Additive.ofMul (f ≫ (𝟙 A.variety)⁻¹) = Additive.ofMul (f ≫ 𝟙 A.variety)⁻¹ at h
    rw [Category.comp_id] at h
    exact Additive.ofMul.injective h
  have hU := (affine_U K k).preimage e
  have hr : Set.range (f⁻¹).left ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec,← hf]
    rintro _ ⟨x,rfl⟩
    change f.left x ∈ ((𝟙 A.variety)⁻¹).left ⁻¹ᵁ (e ⁻¹ᵁ U K k)
    rw [vectorInverseStable e hinv k]
    change hU.fromSpec x ∈ e ⁻¹ᵁ U K k
    exact hU.range_fromSpec.subset ⟨x,rfl⟩
  let j := IsOpenImmersion.lift hU.fromSpec (f⁻¹).left hr
  have hj : j ≫ f.left = (f⁻¹).left := IsOpenImmersion.lift_fac _ _ _
  have hw : j ≫ (standardObject A e k).hom = (standardObject A e k).hom := by
    calc
      _ = j ≫ f.left ≫ A.variety.hom := by rw [Over.w f]
      _ = _ := by rw [← Category.assoc,hj,Over.w]
  exact ⟨Over.homMk j hw,Over.OverMorphism.ext hj⟩

theorem vectorInverseOddCharts [CharZero K] (E : VectorExtension A) :
    ∃ (j : ∀ k, standardObject A e k ⟶ standardObject A e k)
      (s : ∀ k, standardObject A e k ⟶ E.total),
      (∀ k, j k ≫ standardMap A e k = (standardMap A e k)⁻¹) ∧
      (∀ k, s k ≫ E.projection = standardMap A e k) ∧ ∀ k, j k ≫ s k = (s k)⁻¹ := by
  choose j hj using vectorInverseCharts e hinv
  choose s hs ho using fun k => standardOddSection E e k (j k) (hj k)
  exact ⟨j,fun k => s k k,hj,fun k => hs k k,ho⟩

#print axioms vectorInverseOddCharts
end Q484.HeightFull


