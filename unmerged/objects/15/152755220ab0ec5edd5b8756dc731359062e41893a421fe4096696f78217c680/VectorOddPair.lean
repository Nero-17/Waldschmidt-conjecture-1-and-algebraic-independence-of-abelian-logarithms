import Q484.HeightFull.VectorOddSection
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [CharZero K] {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]

def VectorOddAt (k : Fin 3) (j : standardObject A e k ⟶ standardObject A e k)
    (s b : standardObject A e k ⟶ E.total) : Prop :=
  j ≫ b = b⁻¹ ∧ ∀ [Algebra K ℂ]
    (x : Over.mk (fieldSpecMap K ℂ) ⟶ standardObject A e k),
    ∃ v : Fin E.degree → ℂ,
      E.ambientKernel ℂ v = Additive.ofMul (x ≫ s) + Additive.ofMul (x ≫ j ≫ s) ∧
      Additive.ofMul (x ≫ b) = Additive.ofMul (x ≫ s) -
        E.ambientKernel ℂ (fun d => v d / 2)

theorem vectorOddAt (k : Fin 3) (j : standardObject A e k ⟶ standardObject A e k)
    (hj : j ≫ standardMap A e k = (standardMap A e k)⁻¹)
    (s : standardObject A e k ⟶ E.total) (hs : s ≫ E.projection = standardMap A e k) :
    ∃ b : standardObject A e k ⟶ E.total, b ≫ E.projection = standardMap A e k ∧
      VectorOddAt E e k j s b := by
  have hjj : j ≫ j = 𝟙 _ := by
    apply standardMap_cancel A e k
    rw [Category.assoc,hj,Category.id_comp]
    have h := map_neg (restrictPoints A.variety j) (Additive.ofMul (standardMap A e k))
    change Additive.ofMul (j ≫ (standardMap A e k)⁻¹) =
      Additive.ofMul (j ≫ standardMap A e k)⁻¹ at h
    rw [hj,inv_inv] at h
    exact Additive.ofMul.injective h
  obtain ⟨b,hb,ho,half⟩ := vectorOddSectionExact E (standardMap A e k) j hjj hj s hs
  refine ⟨b,hb,ho,?_⟩
  intro _ x
  let a : E.ambientPoints ℂ := Additive.ofMul (x ≫ s)
  let c : E.ambientPoints ℂ := Additive.ofMul (x ≫ b)
  have h : E.project _ a = E.project _ c := by
    change Additive.ofMul ((x ≫ s) ≫ E.projection) = Additive.ofMul ((x ≫ b) ≫ E.projection)
    rw [Category.assoc,Category.assoc,hs,hb]
  let w := vectorAt E a c
  have hw : E.ambientKernel ℂ w = a - c := vectorAt_spec E a c h
  have hh := congrArg (restrictPoints E.total x) half
  simp only [map_add,map_sub] at hh
  refine ⟨w+w,?_,?_⟩
  · rw [map_add,hw]
    exact hh
  · have he : (fun d => (w+w) d / 2) = w := by
      funext d
      rw [Pi.add_apply,add_self_mul_div_two]
    rw [he,hw]
    exact (sub_sub_cancel a c).symm

theorem vectorOddPair (s : ∀ k, standardObject A e k ⟶ E.total)
    (hs : ∀ k, s k ≫ E.projection = standardMap A e k)
    (j₁ : standardObject A e 1 ⟶ standardObject A e 1)
    (j₂ : standardObject A e 2 ⟶ standardObject A e 2)
    (h₁ : j₁ ≫ standardMap A e 1 = (standardMap A e 1)⁻¹)
    (h₂ : j₂ ≫ standardMap A e 2 = (standardMap A e 2)⁻¹) :
    ∃ b : ∀ k, standardObject A e k ⟶ E.total,
      (∀ k, b k ≫ E.projection = standardMap A e k) ∧ b 0 = s 0 ∧
      VectorOddAt E e 1 j₁ (s 1) (b 1) ∧ VectorOddAt E e 2 j₂ (s 2) (b 2) := by
  obtain ⟨b₁,hb₁,ho₁⟩ := vectorOddAt E e 1 j₁ h₁ (s 1) (hs 1)
  obtain ⟨b₂,hb₂,ho₂⟩ := vectorOddAt E e 2 j₂ h₂ (s 2) (hs 2)
  refine ⟨Function.update (Function.update s 1 b₁) 2 b₂,?_,?_,?_,?_⟩
  · intro k
    fin_cases k
    · simpa using hs 0
    · simpa using hb₁
    · simpa using hb₂
  · simp
  · simpa using ho₁
  · simpa using ho₂

#print axioms vectorOddPair
end Q484.HeightFull
