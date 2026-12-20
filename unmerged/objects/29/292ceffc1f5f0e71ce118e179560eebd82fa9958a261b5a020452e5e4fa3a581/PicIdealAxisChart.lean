import Q484.HeightFull.PicGeoRep

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry CategoryTheory.Limits
open AlgebraicGeometry.AffineSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

private theorem picAxisPre {S D E : Scheme} (g : E ⟶ D) (f : D ⟶ S)
    (a : Γ(D, ⊤)) :
    g ≫ homOfVector f (fun _ : Unit => a) =
      homOfVector (g ≫ f) (fun _ : Unit => g.appTop a) := by
  apply AlgebraicGeometry.AffineSpace.hom_ext
  · rw [Category.assoc, homOfVector_over, homOfVector_over]
  intro i
  rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply,
    homOfVector_appTop_coord, homOfVector_appTop_coord]

theorem picIdealAxisChart {K : Type} [Field K] (C : AbelianVariety K)
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left)
    (U : C.variety.left.Opens) (b : Spec (.of K) ⟶ U.toScheme)
    (hb : b ≫ U.ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ C.variety).left)
    (t : 𝔸(Unit; U.toScheme) ≅ pullback L.hom U.ι)
    (ho : t.hom ≫ pullback.snd L.hom U.ι = (𝔸(Unit; U.toScheme) ↘ U.toScheme))
    (hz : homOfVector (𝟙 U.toScheme) (fun _ : Unit => 0) ≫ t.hom ≫
      pullback.fst L.hom U.ι = U.ι ≫ zero) :
    ∃ linear : ∀ X : Over (Spec (.of K)), Γ(X.left, ⊤) ≃
        {f : X.left ⟶ L.left // f ≫ L.hom = (1 : X ⟶ C.variety).left},
      (∀ (X Y : Over (Spec (.of K))) (g : Y ⟶ X) (a : Γ(X.left, ⊤)),
        (linear Y (g.left.appTop a)).val = g.left ≫ (linear X a).val) ∧
      ∀ X, (linear X 0).val = (1 : X ⟶ C.variety).left ≫ zero := by
  let f := fun X : Over (Spec (.of K)) => X.hom ≫ b
  have hf (X : Over (Spec (.of K))) : f X ≫ U.ι = (1 : X ⟶ C.variety).left := by
    unfold f
    rw [Category.assoc,hb]
    exact congrArg (fun z : X ⟶ C.variety => z.left)
      (MonObj.comp_one (Q484.Height.lineBase X))
  let F := fun (X : Over (Spec (.of K))) (a : Γ(X.left, ⊤)) =>
    homOfVector (f X) (fun _ : Unit => a) ≫ t.hom ≫ pullback.fst L.hom U.ι
  have hF (X : Over (Spec (.of K))) (a : Γ(X.left, ⊤)) :
      F X a ≫ L.hom = (1 : X ⟶ C.variety).left := by
    unfold F
    rw [Category.assoc,Category.assoc,pullback.condition,← Category.assoc t.hom,
      ho,← Category.assoc,homOfVector_over,hf]
  let H := fun (X : Over (Spec (.of K))) (a : Γ(X.left, ⊤)) =>
    (⟨F X a,hF X a⟩ : {p : X.left ⟶ L.left // p ≫ L.hom = (1 : X ⟶ C.variety).left})
  have bij (X : Over (Spec (.of K))) : Function.Bijective (H X) := by
    constructor
    · intro a d eq
      have he : F X a = F X d := congrArg Subtype.val eq
      unfold F at he
      have e := (cancel_mono (t.hom ≫ pullback.fst L.hom U.ι)).mp he
      simpa only [homOfVector_appTop_coord] using
        congrArg (fun z : X.left ⟶ 𝔸(Unit; U.toScheme) => z.appTop (coord U.toScheme ())) e
    intro p
    let v := pullback.lift p.val (f X) (p.property.trans (hf X).symm)
    have hv : (v ≫ t.inv) ≫ (𝔸(Unit; U.toScheme) ↘ U.toScheme) = f X := by
      rw [← ho,Category.assoc,Iso.inv_hom_id_assoc]
      exact pullback.lift_snd _ _ _
    let w : PicGeoPt (𝔸(Unit; U.toScheme) ↘ U.toScheme) (f X) := ⟨v ≫ t.inv,hv⟩
    refine ⟨picGeoAffine (f X) w, Subtype.ext ?_⟩
    have ew : homOfVector (f X) (fun _ : Unit => picGeoAffine (f X) w) = v ≫ t.inv :=
      congrArg Subtype.val ((picGeoAffine (f X)).symm_apply_apply w)
    change F X _ = p.val
    unfold F
    rw [ew,Category.assoc,Iso.inv_hom_id_assoc]
    exact pullback.lift_fst _ _ _
  refine ⟨fun X => Equiv.ofBijective (H X) (bij X), ?_, ?_⟩
  · intro X Y g a
    change F Y (g.left.appTop a) = g.left ≫ F X a
    unfold F
    have fg : g.left ≫ f X = f Y := by unfold f; rw [← Category.assoc,Over.w]
    rw [← Category.assoc g.left,picAxisPre,fg]
  intro X
  change F X 0 = _
  unfold F
  rw [← hf,Category.assoc,← hz,← Category.assoc (f X),picAxisPre,Category.comp_id,map_zero]

#print axioms picIdealAxisChart
end Q484.HeightFull
