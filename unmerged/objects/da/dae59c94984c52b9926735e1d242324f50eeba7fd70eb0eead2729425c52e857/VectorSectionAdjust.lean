import Q484.HeightFull.VectorSection
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {K I : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)

theorem vectorSectionAdjust (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i) (i : I)
    (ψ : Fin E.degree → Γ(A.variety.left,e ⁻¹ᵁ U K i)) :
    ∃ t : ∀ k, standardObject A e k ⟶ E.total,
      (∀ k, t k ≫ E.projection = standardMap A e k) ∧
      (∀ k, k ≠ i → t k = s k) ∧
      ∀ (L : Type) [Field L] [Algebra K L] (y : A.pointsOver L)
        (hy : y.toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K i),
        vectorAt E (sectionValueAt E e t i y hy) (sectionValueAt E e s i y hy) =
          fun d => ambientEval (e ⁻¹ᵁ U K i) y.toMul hy (ψ d) := by
  classical
  let R := Γ(A.variety.left,e ⁻¹ᵁ U K i)
  let T := standardObject A e i
  let v := fun d => (Scheme.ΓSpecIso (.of R)).inv (ψ d)
  let x : schemePoints E.total T := Additive.ofMul (s i)
  let t := Function.update s i (E.kernel T v + x).toMul
  have ht : t i = (E.kernel T v + x).toMul := Function.update_self _ _ _
  have off (k) (hk : k ≠ i) : t k = s k := Function.update_of_ne hk _ _
  refine ⟨t,?_,off,?_⟩
  · intro k
    by_cases hk : k = i
    · subst k
      rw [ht]
      apply Additive.ofMul.injective
      change E.project T (E.kernel T v + x) = _
      have hz : E.project T (E.kernel T v) = 0 := by
        rw [← AddMonoidHom.mem_ker,E.project_kernel]
        exact ⟨v,rfl⟩
      rw [map_add,hz,zero_add]
      exact congrArg Additive.ofMul (hs i)
    · rw [off k hk,hs]
  · intro L _ _ y hy
    let φ := ambientEval (e ⁻¹ᵁ U K i) y.toMul hy
    let r := restrictPoints E.total (chartPull φ)
    apply vectorAt_unique
    unfold sectionValueAt
    rw [ht]
    change _ = r (E.kernel T v + x) - r x
    rw [map_add,add_sub_cancel_right]
    unfold r
    rw [E.natural]
    apply congrArg (E.kernel (Over.mk (fieldSpecMap K L)))
    funext d
    let f := Spec.map (CommRingCat.ofHom φ.toRingHom)
    change (Scheme.ΓSpecIso (.of L)).inv (φ (ψ d)) = f.appTop (v d)
    have hv : (Scheme.ΓSpecIso (.of L)).hom (f.appTop (v d)) =
        φ ((Scheme.ΓSpecIso (.of R)).hom (v d)) :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ.toRingHom)) (v d)
    have he : (Scheme.ΓSpecIso (.of R)).hom (v d) = ψ d :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).inv_hom_id _
    rw [he] at hv
    rw [← hv]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of L)).hom_inv_id _

#print axioms vectorSectionAdjust
end Q484.HeightFull
