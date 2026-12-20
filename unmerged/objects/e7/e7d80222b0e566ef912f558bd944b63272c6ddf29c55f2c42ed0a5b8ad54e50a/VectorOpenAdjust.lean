import Q484.HeightFull.VectorOriginAdjust
import Q484.HeightFull.VectorOpenSquare
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

theorem vectorOpenAdjust {K : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (i : vectorOpen A (e ⁻¹ᵁ U K 2) ⟶ standardObject A e 2) [IsIso i]
    (v : Fin E.degree → Γ((vectorOpen A (e ⁻¹ᵁ U K 2)).left, ⊤)) :
    ∃ t : ∀ k, standardObject A e k ⟶ E.total,
      (∀ k, t k ≫ E.projection = standardMap A e k) ∧ t 1 = s 1 ∧
      Additive.ofMul (i ≫ t 2) = (Additive.ofMul (i ≫ s 2) :
        schemePoints E.total (vectorOpen A (e ⁻¹ᵁ U K 2))) -
        E.kernel (vectorOpen A (e ⁻¹ᵁ U K 2)) v ∧ t 0 = s 0 := by
  let V := vectorOpen A (e ⁻¹ᵁ U K 2)
  let x : schemePoints E.total V := Additive.ofMul (i ≫ s 2)
  let t := Function.update s 2 (inv i ≫ (x - E.kernel V v).toMul)
  have ht : t 2 = inv i ≫ (x - E.kernel V v).toMul := Function.update_self _ _ _
  have off (k : Fin 3) (hk : k ≠ 2) : t k = s k := Function.update_of_ne hk _ _
  refine ⟨t,?_,off 1 (by decide),?_,off 0 (by decide)⟩
  · intro k
    by_cases h : k = 2
    · subst k
      apply (cancel_epi i).mp
      rw [ht,← Category.assoc,IsIso.hom_inv_id_assoc,← hs 2,← Category.assoc]
      apply Additive.ofMul.injective
      change E.project V (x - E.kernel V v) = E.project V x
      have hz : E.project V (E.kernel V v) = 0 := by
        rw [← AddMonoidHom.mem_ker,E.project_kernel]
        exact ⟨v,rfl⟩
      rw [map_sub,hz,sub_zero]
    rw [off k h,hs]
  · rw [ht,IsIso.hom_inv_id_assoc]
    rfl

#print axioms vectorOpenAdjust
end Q484.HeightFull
