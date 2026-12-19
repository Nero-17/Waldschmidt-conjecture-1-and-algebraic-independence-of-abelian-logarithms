import Q484.AddSection.StandardPoint
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {K I : Type} [Field K] [CharZero K] {A : AbelianVariety K} (E : VectorExtension A)

/-- Subtract half the sum of a lift and its pullback by inversion.
Only the vector kernel is divided by two. -/
theorem vectorOddSectionExact {T : Over (Spec (.of K))} (f : T ⟶ A.variety)
    (j : T ⟶ T) (hj : j ≫ j = 𝟙 T) (hf : j ≫ f = f⁻¹)
    (s : T ⟶ E.total) (hs : s ≫ E.projection = f) :
    ∃ b : T ⟶ E.total, b ≫ E.projection = f ∧ j ≫ b = b⁻¹ ∧
      (Additive.ofMul s - Additive.ofMul b) + (Additive.ofMul s - Additive.ofMul b) =
        Additive.ofMul s + Additive.ofMul (j ≫ s) := by
  let x : schemePoints E.total T := Additive.ofMul s
  let r := restrictPoints E.total j
  have hxx : r (r x) = x := by
    change Additive.ofMul (j ≫ j ≫ s) = Additive.ofMul s
    rw [← Category.assoc,hj,Category.id_comp]
  have hx : E.project T x = Additive.ofMul f := congrArg Additive.ofMul hs
  have hr : E.project T (r x) = -Additive.ofMul f := by
    change Additive.ofMul ((j ≫ s) ≫ E.projection) = Additive.ofMul f⁻¹
    rw [Category.assoc,hs,hf]
  have hm : x + r x ∈ (E.project T).ker := by
    rw [AddMonoidHom.mem_ker,map_add,hx,hr,add_neg_cancel]
  rw [E.project_kernel] at hm
  obtain ⟨v,hv⟩ := hm
  have hfixed : (fun d => j.left.appTop (v d)) = v := by
    apply E.faithful T
    rw [← E.natural j v,hv]
    change r (x + r x) = x + r x
    rw [map_add,hxx,add_comm]
  let c := algebraMap K Γ(T.left,⊤) ((2 : K)⁻¹)
  have hc : (2 : Γ(T.left,⊤)) * c = 1 := by
    unfold c
    rw [← map_ofNat (algebraMap K Γ(T.left,⊤)) 2,← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
  have hjc : j.left.appTop c = c := by
    have h := congrArg j.left.appTop hc
    rw [map_mul,map_ofNat,map_one] at h
    calc
      j.left.appTop c = j.left.appTop c * (2 * c) := by rw [hc,mul_one]
      _ = c := by rw [← mul_assoc,mul_comm _ (2 : Γ(T.left,⊤)),h,one_mul]
  let w := fun d => c * v d
  have hw : w + w = v := by
    funext d
    change c * v d + c * v d = v d
    rw [← two_mul,← mul_assoc,hc,one_mul]
  have hinv : r (E.kernel T w) = E.kernel T w := by
    unfold r
    rw [E.natural]
    apply congrArg (E.kernel T)
    funext d
    unfold w
    rw [map_mul,hjc,show j.left.appTop (v d) = v d from congrFun hfixed d]
  have hz : E.project T (E.kernel T w) = 0 := by
    rw [← AddMonoidHom.mem_ker,E.project_kernel]
    exact ⟨w,rfl⟩
  refine ⟨(x - E.kernel T w).toMul,?_,?_,?_⟩
  · apply Additive.ofMul.injective
    change E.project T (x - E.kernel T w) = _
    rw [map_sub,hx,hz,sub_zero]
  · apply Additive.ofMul.injective
    change r (x - E.kernel T w) = -(x - E.kernel T w)
    have hsum : E.kernel T w + E.kernel T w = x + r x := by rw [← map_add,hw,hv]
    rw [map_sub,hinv,eq_neg_iff_add_eq_zero]
    calc
      _ = x + r x - (E.kernel T w + E.kernel T w) := by abel
      _ = 0 := by rw [hsum,sub_self]
  · change (x - (x - E.kernel T w)) + (x - (x - E.kernel T w)) = x + r x
    rw [sub_sub_cancel,← map_add,hw,hv]

theorem vectorOddSection {T : Over (Spec (.of K))} (f : T ⟶ A.variety)
    (j : T ⟶ T) (hj : j ≫ j = 𝟙 T) (hf : j ≫ f = f⁻¹)
    (s : T ⟶ E.total) (hs : s ≫ E.projection = f) :
    ∃ b : T ⟶ E.total, b ≫ E.projection = f ∧ j ≫ b = b⁻¹ := by
  obtain ⟨b,hb,ho,_⟩ := vectorOddSectionExact E f j hj hf s hs
  exact ⟨b,hb,ho⟩

#print axioms vectorOddSection

theorem standardOddSection (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (i : I) (j : standardObject A e i ⟶ standardObject A e i)
    (hj : j ≫ standardMap A e i = (standardMap A e i)⁻¹) :
    ∃ s : ∀ k, standardObject A e k ⟶ E.total,
      (∀ k, s k ≫ E.projection = standardMap A e k) ∧ j ≫ s i = (s i)⁻¹ := by
  classical
  have hjj : j ≫ j = 𝟙 _ := by
    apply standardMap_cancel A e i
    rw [Category.assoc,hj,Category.id_comp]
    have h := map_neg (restrictPoints A.variety j) (Additive.ofMul (standardMap A e i))
    change Additive.ofMul (j ≫ (standardMap A e i)⁻¹) =
      Additive.ofMul (j ≫ standardMap A e i)⁻¹ at h
    rw [hj,inv_inv] at h
    exact Additive.ofMul.injective h
  obtain ⟨s,hs,_⟩ := standardSections E e
  obtain ⟨b,hb,hj'⟩ := vectorOddSection E (standardMap A e i) j hjj hj (s i) (hs i)
  refine ⟨Function.update s i b,?_,?_⟩
  · intro k
    by_cases hk : k = i
    · subst k
      rw [Function.update_self,hb]
    · rw [Function.update_of_ne hk,hs]
  · rw [Function.update_self,hj']

#print axioms standardOddSection
end Q484.HeightFull
