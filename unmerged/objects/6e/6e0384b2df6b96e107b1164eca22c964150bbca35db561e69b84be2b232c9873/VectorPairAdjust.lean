import Q484.HeightFull.VectorSectionAdjust
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)

theorem vectorPairAdjust (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (v : Fin E.degree → Γ(A.variety.left,e ⁻¹ᵁ U K 2))
    (g : Fin E.degree → Γ(A.variety.left,e ⁻¹ᵁ U K 1)) :
    ∃ t : ∀ k, standardObject A e k ⟶ E.total,
      (∀ k, t k ≫ E.projection = standardMap A e k) ∧ t 0 = s 0 ∧
      ∀ (L : Type) [Field L] [Algebra K L] (y : A.pointsOver L)
        (hz : y.toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K 2)
        (hy : y.toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K 1),
        vectorAt E (sectionValueAt E e t 2 y hz) (sectionValueAt E e t 1 y hy) =
          fun d => vectorAt E (sectionValueAt E e s 2 y hz) (sectionValueAt E e s 1 y hy) d -
            ambientEval (e ⁻¹ᵁ U K 2) y.toMul hz (v d) -
            ambientEval (e ⁻¹ᵁ U K 1) y.toMul hy (g d) := by
  obtain ⟨u,hu,off,hv⟩ := vectorSectionAdjust E e s hs 2 (-v)
  obtain ⟨t,ht,rest,hg⟩ := vectorSectionAdjust E e u hu 1 g
  refine ⟨t,ht,(rest 0 (by decide)).trans (off 0 (by decide)),?_⟩
  intro L _ _ y hz hy
  have h₂ : sectionValueAt E e t 2 y hz = sectionValueAt E e u 2 y hz := by
    unfold sectionValueAt
    rw [rest 2 (by decide)]
  have h₁ : sectionValueAt E e u 1 y hy = sectionValueAt E e s 1 y hy := by
    unfold sectionValueAt
    rw [off 1 (by decide)]
  have he : vectorAt E (sectionValueAt E e t 2 y hz) (sectionValueAt E e t 1 y hy) =
      vectorAt E (sectionValueAt E e s 2 y hz) (sectionValueAt E e s 1 y hy) +
      vectorAt E (sectionValueAt E e u 2 y hz) (sectionValueAt E e s 2 y hz) -
      vectorAt E (sectionValueAt E e t 1 y hy) (sectionValueAt E e u 1 y hy) := by
    apply vectorAt_unique
    rw [map_sub,map_add,vectorAt_spec E _ _ ((sectionValueAt_project E e s hs 2 y hz).trans
      (sectionValueAt_project E e s hs 1 y hy).symm),
      vectorAt_spec E _ _ ((sectionValueAt_project E e u hu 2 y hz).trans
      (sectionValueAt_project E e s hs 2 y hz).symm),
      vectorAt_spec E _ _ ((sectionValueAt_project E e t ht 1 y hy).trans
      (sectionValueAt_project E e u hu 1 y hy).symm),h₂,h₁]
    abel
  rw [he,hv L y hz,hg L y hy]
  funext d
  simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply,map_neg,sub_eq_add_neg]

#print axioms vectorPairAdjust
theorem vectorAffineAdjust (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (v : Fin E.degree → Γ(A.variety.left,e ⁻¹ᵁ U K 2))
    :
    ∃ t : ∀ k, standardObject A e k ⟶ E.total,
      (∀ k, t k ≫ E.projection = standardMap A e k) ∧ t 0 = s 0 ∧ t 1 = s 1 ∧
      ∀ (L : Type) [Field L] [Algebra K L] (y : A.pointsOver L)
        (hz : y.toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K 2)
        (hy : y.toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K 1),
        vectorAt E (sectionValueAt E e t 2 y hz) (sectionValueAt E e t 1 y hy) =
          fun d => vectorAt E (sectionValueAt E e s 2 y hz) (sectionValueAt E e s 1 y hy) d -
            ambientEval (e ⁻¹ᵁ U K 2) y.toMul hz (v d) := by
  obtain ⟨t,ht,off,hv⟩ := vectorSectionAdjust E e s hs 2 (-v)
  refine ⟨t,ht,off 0 (by decide),off 1 (by decide),?_⟩
  intro L _ _ y hz hy
  have h₁ : sectionValueAt E e t 1 y hy = sectionValueAt E e s 1 y hy := by
    unfold sectionValueAt
    rw [off 1 (by decide)]
  have he : vectorAt E (sectionValueAt E e t 2 y hz) (sectionValueAt E e t 1 y hy) =
      vectorAt E (sectionValueAt E e s 2 y hz) (sectionValueAt E e s 1 y hy) +
      vectorAt E (sectionValueAt E e t 2 y hz) (sectionValueAt E e s 2 y hz) := by
    apply vectorAt_unique
    rw [map_add,vectorAt_spec E _ _ ((sectionValueAt_project E e s hs 2 y hz).trans
      (sectionValueAt_project E e s hs 1 y hy).symm),
      vectorAt_spec E _ _ ((sectionValueAt_project E e t ht 2 y hz).trans
      (sectionValueAt_project E e s hs 2 y hz).symm),h₁]
    abel
  rw [he,hv L y hz]
  funext d
  simp only [Pi.add_apply,Pi.neg_apply,map_neg,sub_eq_add_neg]

#print axioms vectorAffineAdjust
end Q484.HeightFull

