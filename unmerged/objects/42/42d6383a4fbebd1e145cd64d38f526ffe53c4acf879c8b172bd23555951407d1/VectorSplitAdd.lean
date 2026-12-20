import Q484.HeightFull.VectorProductConstant
import Q484.Geometry.ProperFunctions
import Q484.Geometry.MonHom
import Q484.AddSection.StandardPoint
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)

theorem vectorSplitAddOfConstant (s : A.variety ⟶ E.total)
    (hs : s ≫ E.projection = 𝟙 A.variety)
    (hc : ∀ x : Γ((A.variety ⨯ A.variety).left, ⊤),
      ∃ k : K, x = baseConstant (A.variety ⨯ A.variety) k) :
    ∃ t : A.variety ⟶ E.total, IsMonHom t ∧ t ≫ E.projection = 𝟙 A.variety := by
  let t := s / ((1 : A.variety ⟶ A.variety) ≫ s)
  have ht : t ≫ E.projection = 𝟙 A.variety := by
    have h := map_sub (E.project A.variety) (Additive.ofMul s)
      (Additive.ofMul ((1 : A.variety ⟶ A.variety) ≫ s))
    change Additive.ofMul (t ≫ E.projection) = Additive.ofMul (s ≫ E.projection) -
      Additive.ofMul ((1 ≫ s) ≫ E.projection) at h
    rw [Category.assoc,hs,Category.comp_id] at h
    exact Additive.ofMul.injective (h.trans (sub_zero _))
  refine ⟨t,?_,ht⟩
  let T := A.variety ⨯ A.variety
  let a : T ⟶ A.variety := prod.fst
  let b : T ⟶ A.variety := prod.snd
  let j : T ⟶ T := prod.lift (1 : T ⟶ A.variety) 1
  let d : schemePoints E.total T := Additive.ofMul ((a * b) ≫ t) -
    Additive.ofMul ((a ≫ t) * (b ≫ t))
  have hd : d ∈ (E.project T).ker := by
    rw [AddMonoidHom.mem_ker]
    unfold d
    rw [map_sub,sub_eq_zero]
    change Additive.ofMul (((a * b) ≫ t) ≫ E.projection) =
      E.project T (Additive.ofMul (a ≫ t) + Additive.ofMul (b ≫ t))
    rw [map_add]
    change Additive.ofMul (((a * b) ≫ t) ≫ E.projection) =
      Additive.ofMul (((a ≫ t) ≫ E.projection) * ((b ≫ t) ≫ E.projection))
    simp only [Category.assoc,ht,Category.comp_id]
  rw [E.project_kernel] at hd
  obtain ⟨v,hv⟩ := hd
  have hj : restrictPoints E.total j d = d := by
    rw [← hv,E.natural]
    apply congrArg (E.kernel T)
    funext i
    obtain ⟨k,hk⟩ := hc (v i)
    rw [hk]
    change (j.left ≫ T.hom).appTop ((Scheme.ΓSpecIso (.of K)).inv k) =
      T.hom.appTop ((Scheme.ΓSpecIso (.of K)).inv k)
    rw [Over.w]
  have h0 : (1 : T ⟶ A.variety) ≫ t = 1 := by
    change (restrictPoints E.total (1 : T ⟶ A.variety)
      (Additive.ofMul s - Additive.ofMul ((1 : A.variety ⟶ A.variety) ≫ s))).toMul = 1
    rw [map_sub]
    change ((1 : T ⟶ A.variety) ≫ s) / ((1 : T ⟶ A.variety) ≫ (1 : A.variety ⟶ A.variety) ≫ s) = 1
    rw [← Category.assoc,MonObj.comp_one,div_eq_mul_inv,mul_inv_cancel]
  have he : (a * b) ≫ t = (a ≫ t) * (b ≫ t) := by
    apply Additive.ofMul.injective
    apply sub_eq_zero.mp
    change d = 0
    rw [← hj]
    unfold d
    rw [map_sub]
    change Additive.ofMul (j ≫ (a * b) ≫ t) -
      Additive.ofMul (j ≫ ((a ≫ t) * (b ≫ t))) = 0
    rw [← Category.assoc,MonObj.comp_mul j a b,MonObj.comp_mul j (a ≫ t) (b ≫ t),← Category.assoc,
      ← Category.assoc,show j ≫ a = 1 from prod.lift_fst _ _,
      show j ≫ b = 1 from prod.lift_snd _ _,one_mul,h0,one_mul,sub_self]
  apply isMonHom_of_additive
  intro U x y
  have hu := congrArg (fun f : T ⟶ E.total => prod.lift x.toMul y.toMul ≫ f) he
  simp only [a,b,← Category.assoc,MonObj.comp_mul,prod.lift_fst,prod.lift_snd] at hu
  exact hu

#print axioms vectorSplitAddOfConstant

theorem vectorSplitAdd (s : A.variety ⟶ E.total)
    (hs : s ≫ E.projection = 𝟙 A.variety) :
    ∃ t : A.variety ⟶ E.total, IsMonHom t ∧ t ≫ E.projection = 𝟙 A.variety :=
  vectorSplitAddOfConstant E s hs (vectorProductConstant A)

#print axioms vectorSplitAdd
end Q484.HeightFull




