import Q484.HeightFull.VectorSection
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

theorem vectorOriginAdjust {K : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (v : Fin E.degree → Γ((standardObject A e 2).left, ⊤)) :
    ∃ t : ∀ i, standardObject A e i ⟶ E.total,
      (∀ i, t i ≫ E.projection = standardMap A e i) ∧ t 1 = s 1 ∧
      Additive.ofMul (t 2) = (Additive.ofMul (s 2) : schemePoints E.total (standardObject A e 2)) -
        E.kernel (standardObject A e 2) v ∧ t 0 = s 0 := by
  let U := standardObject A e 2
  let x : schemePoints E.total U := Additive.ofMul (s 2)
  let t := Function.update s 2 (x - E.kernel U v).toMul
  have ht : t 2 = (x - E.kernel U v).toMul := Function.update_self _ _ _
  have off (k : Fin 3) (hk : k ≠ 2) : t k = s k := Function.update_of_ne hk _ _
  refine ⟨t,?_,off 1 (by decide),congrArg Additive.ofMul ht,off 0 (by decide)⟩
  intro k
  by_cases h : k = 2
  · subst k
    rw [ht]
    apply Additive.ofMul.injective
    change E.project U (x - E.kernel U v) = _
    have hz : E.project U (E.kernel U v) = 0 := by
      rw [← AddMonoidHom.mem_ker,E.project_kernel]
      exact ⟨v,rfl⟩
    rw [map_sub,hz,sub_zero]
    exact congrArg Additive.ofMul (hs 2)
  rw [off k h,hs]

#print axioms vectorOriginAdjust
end Q484.HeightFull
