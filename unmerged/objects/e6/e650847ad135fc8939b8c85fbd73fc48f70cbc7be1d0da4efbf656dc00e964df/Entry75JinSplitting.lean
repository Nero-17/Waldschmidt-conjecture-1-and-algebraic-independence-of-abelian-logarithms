import Q484.JointCrystal.Entry75JinRigid
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {L : Type} [Field L] (C : AbelianVariety L)
  {T H : Over (Spec (.of L))} [GrpObj T] [IsCommMonObj T] [IsAffine T.left]
  [GrpObj H] [IsCommMonObj H]
  (i : T ⟶ H) [Mono i] [IsMonHom i] (p : H ⟶ C.variety) [IsMonHom p]
  (ker : ∀ U (f : U ⟶ H), f ≫ p = 1 → ∃ b, b ≫ i = f)

include ker in
theorem entry75JinRigidMap (s : C.variety ⟶ H) [IsMonHom (s ≫ p)]
    (one : (1 : fieldSource L ⟶ C.variety) ≫ s = 1)
    (x y : fieldSource L ⟶ C.variety) :
    (x * y) ≫ s = (x ≫ s) * (y ≫ s) := by
  let t : C.variety ⟶ fieldSource L := Over.homMk C.variety.hom (Category.comp_id _)
  have ht (a : fieldSource L ⟶ C.variety) : a ≫ t = 𝟙 _ := by
    apply Over.OverMorphism.ext
    exact Over.w a
  let c := t ≫ y
  let f := ((𝟙 C.variety * c) ≫ s) / (s * (c ≫ s))
  have hf : f ≫ p = 1 := by
    unfold f
    rw [GrpObj.div_comp,MonObj.mul_comp s (c ≫ s) p,Category.assoc,Category.assoc c,
      MonObj.mul_comp (𝟙 C.variety) c (s ≫ p),Category.id_comp,div_eq_mul_inv,mul_inv_cancel]
  obtain ⟨b,hb⟩ := ker _ f hf
  have hc (a : fieldSource L ⟶ C.variety) : a ≫ c = y := by
    unfold c
    rw [← Category.assoc,ht,Category.id_comp]
  have eval (a : fieldSource L ⟶ C.variety) :
      a ≫ f = ((a*y) ≫ s) / ((a ≫ s) * (y ≫ s)) := by
    unfold f
    rw [GrpObj.comp_div,← Category.assoc,MonObj.comp_mul,Category.comp_id,hc,
      MonObj.comp_mul,← Category.assoc a c,hc]
  have h1 : (1 : fieldSource L ⟶ C.variety) ≫ b = 1 := by
    apply (cancel_mono i).mp
    rw [Category.assoc,hb,eval,one_mul,one,one_mul,div_eq_mul_inv,mul_inv_cancel,MonObj.one_comp]
  have h := curve_affine_rigid C T b h1
  rw [h,MonObj.one_comp] at hb
  have he := eval x
  rw [← hb,MonObj.comp_one] at he
  exact div_eq_one.mp he.symm

include ker in
theorem entry75JinSplitting (s : C.variety ⟶ H) [IsMonHom (s ≫ p)]
    (one : (1 : fieldSource L ⟶ C.variety) ≫ s = 1) :
    ∃ u : schemePoints C.variety (fieldSource L) →+ schemePoints H (fieldSource L),
      ∀ x, (u x).toMul = x.toMul ≫ s := by
  refine ⟨{ toFun := fun x => Additive.ofMul (x.toMul ≫ s)
            map_zero' := congrArg Additive.ofMul one
            map_add' := fun x y => congrArg Additive.ofMul
              (entry75JinRigidMap C i p ker s one x.toMul y.toMul) },fun _ => rfl⟩

#print axioms entry75JinSplitting
end
end Q484.JointCrystal
