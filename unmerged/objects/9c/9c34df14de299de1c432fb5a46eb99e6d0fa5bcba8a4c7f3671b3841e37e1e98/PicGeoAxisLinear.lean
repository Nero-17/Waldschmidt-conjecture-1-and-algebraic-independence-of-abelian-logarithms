import Q484.HeightFull.PicGeoGlueNat

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry CategoryTheory.Limits
open AlgebraicGeometry.AffineSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

private theorem picGeoAxisPre {S D E : Scheme} (g : E ⟶ D) (f : D ⟶ S)
    (a : Γ(D, ⊤)) :
    g ≫ homOfVector f (fun _ : Unit => a) =
      homOfVector (g ≫ f) (fun _ : Unit => g.appTop a) := by
  apply AlgebraicGeometry.AffineSpace.hom_ext
  · rw [Category.assoc, homOfVector_over, homOfVector_over]
  intro i
  rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply,
    homOfVector_appTop_coord, homOfVector_appTop_coord]

theorem picGeoAxisLinear {K : Type} [Field K] (C : AbelianVariety K)
    (L : Over C.variety.left) (U : C.variety.left.Opens) (b : Spec (.of K) ⟶ U.toScheme)
    (hb : b ≫ U.ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ C.variety).left)
    (j : 𝔸(Unit; U.toScheme) ⟶ L.left)
    (H : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) j U.ι L.hom)
    (d : Γ(Spec (.of K), ⊤)ˣ) :
    ∃ linear : ∀ X : Over (Spec (.of K)), Γ(X.left, ⊤) ≃
        {f : X.left ⟶ L.left // f ≫ L.hom = (1 : X ⟶ C.variety).left},
      (∀ (X Y : Over (Spec (.of K))) (g : Y ⟶ X) (a : Γ(X.left, ⊤)),
        (linear Y (g.left.appTop a)).val = g.left ≫ (linear X a).val) ∧
      ∀ X a, (linear X a).val =
        homOfVector (X.hom ≫ b) (fun _ : Unit => a * X.hom.appTop d.val) ≫ j := by
  let f := fun X : Over (Spec (.of K)) => X.hom ≫ b
  have hf (X : Over (Spec (.of K))) : f X ≫ U.ι = (1 : X ⟶ C.variety).left := by
    unfold f
    rw [Category.assoc,hb]
    exact congrArg (fun z : X ⟶ C.variety => z.left)
      (MonObj.comp_one (Q484.Height.lineBase X))
  let F := fun (X : Over (Spec (.of K))) (a : Γ(X.left, ⊤)) =>
    homOfVector (f X) (fun _ : Unit => a) ≫ j
  have hF (X : Over (Spec (.of K))) (a : Γ(X.left, ⊤)) :
      F X a ≫ L.hom = (1 : X ⟶ C.variety).left := by
    unfold F
    rw [Category.assoc, ← H.w, ← Category.assoc, homOfVector_over, hf]
  let G := fun (X : Over (Spec (.of K))) (a : Γ(X.left, ⊤)) =>
    (⟨F X a,hF X a⟩ : {p : X.left ⟶ L.left // p ≫ L.hom = (1 : X ⟶ C.variety).left})
  have bij (X : Over (Spec (.of K))) : Function.Bijective (G X) := by
    constructor
    · intro a c eq
      have e : homOfVector (f X) (fun _ : Unit => a) =
          homOfVector (f X) (fun _ : Unit => c) := by
        apply H.hom_ext
        · rw [homOfVector_over,homOfVector_over]
        · exact congrArg Subtype.val eq
      simpa only [homOfVector_appTop_coord] using
        congrArg (fun z : X.left ⟶ 𝔸(Unit; U.toScheme) => z.appTop (coord U.toScheme ())) e
    intro p
    let v := H.lift (f X) p.val ((hf X).trans p.property.symm)
    have hv : v ≫ (𝔸(Unit; U.toScheme) ↘ U.toScheme) = f X := H.lift_fst _ _ _
    let w : PicGeoPt (𝔸(Unit; U.toScheme) ↘ U.toScheme) (f X) := ⟨v,hv⟩
    refine ⟨picGeoAffine (f X) w, Subtype.ext ?_⟩
    have ew : homOfVector (f X) (fun _ : Unit => picGeoAffine (f X) w) = v :=
      congrArg Subtype.val ((picGeoAffine (f X)).symm_apply_apply w)
    change F X _ = p.val
    unfold F
    rw [ew]
    exact H.lift_snd _ _ _
  let scale (X : Over (Spec (.of K))) : Γ(X.left, ⊤) ≃ Γ(X.left, ⊤) :=
    { toFun := fun a => a * (picGeoGlueUnit X.hom d).val
      invFun := fun a => a * ((picGeoGlueUnit X.hom d)⁻¹).val
      left_inv := by intro a; dsimp only; rw [mul_assoc, Units.mul_inv, mul_one]
      right_inv := by intro a; dsimp only; rw [mul_assoc, Units.inv_mul, mul_one] }
  refine ⟨fun X => (scale X).trans (Equiv.ofBijective (G X) (bij X)), ?_, fun _ _ => rfl⟩
  intro X Y g a
  change F Y (g.left.appTop a * Y.hom.appTop d.val) =
    g.left ≫ F X (a * X.hom.appTop d.val)
  unfold F
  have fg : g.left ≫ f X = f Y := by unfold f; rw [← Category.assoc,Over.w]
  have hd : g.left.appTop (X.hom.appTop d.val) = Y.hom.appTop d.val := by
    have h := congrArg (fun z : Y.left ⟶ Spec (.of K) => z.appTop d.val) (Over.w g)
    simpa only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] using h
  rw [← Category.assoc g.left,picGeoAxisPre,fg,map_mul,hd]

#print axioms picGeoAxisLinear
end Q484.HeightFull

