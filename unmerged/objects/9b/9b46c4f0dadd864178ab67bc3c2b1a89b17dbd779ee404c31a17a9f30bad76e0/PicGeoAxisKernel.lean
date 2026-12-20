import Q484.HeightFull.PicGeoAxisAction
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
open Q484.JointCrystal.WindowTorus
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
variable {K : Type} [Field K] {C : AbelianVariety K} [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
attribute [local instance] sectionAlgebra Q484.JointCrystal.WindowTorus.group

theorem picGeoAxisActionKernel (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (b : K) (x : C.points) (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left)
    [IsClosedImmersion zero] [GrpObj (picIdealTotal C L zero)]
    (inc : ∀ i : PicGeoPair e b x, 𝔸(Unit; i.W.toScheme) ⟶ L.left)
    (act : PicGeoAxisAction e b x L zero inc)
    (o : PicGeoPair e b x) (p : Spec (.of K) ⟶ o.W.toScheme)
    (d : Γ(Spec (.of K),⊤)ˣ)
    (hd : ∀ X : Over (Spec (.of K)), (1 : X ⟶ picIdealTotal C L zero).left ≫
      (picIdealInc C L zero).left = homOfVector (X.hom ≫ p)
        (fun _ : Unit => X.hom.appTop d.val) ≫ inc o)
    (linear : ∀ X : Over (Spec (.of K)), Γ(X.left, ⊤) ≃
      {f : X.left ⟶ L.left // f ≫ L.hom = (1 : X ⟶ C.variety).left})
    (nat : ∀ (X Y : Over (Spec (.of K))) (g : Y ⟶ X) (a : Γ(X.left, ⊤)),
      (linear Y (g.left.appTop a)).val = g.left ≫ (linear X a).val)
    (calcLine : ∀ X a, (linear X a).val =
      homOfVector (X.hom ≫ p) (fun _ : Unit => a * X.hom.appTop d.val) ≫ inc o)
    (avoid : ∀ X a, IsUnit a ↔ Set.range (linear X a).val ⊆ (Set.range zero)ᶜ) :
    ∃ (axis : Q484.Mixed.schemeTorus K Unit ⟶ picIdealTotal C L zero)
      (_ : IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ picIdealTotal C L zero from axis)),
      IsPullback axis (lineBase _) (picIdealProj C L zero) (1 : Over.mk (𝟙 _) ⟶ C.variety) ∧
      ∀ (X : Over (Spec (.of K))) (z : X ⟶ Q484.Mixed.schemeTorus K Unit),
        (z ≫ axis).left ≫ (picIdealInc C L zero).left =
          homOfVector (X.hom ≫ p) (fun _ : Unit =>
            (pointEquiv K Unit X z ()).val * X.hom.appTop d.val) ≫ inc o := by
  let A := fun X => picIdealAxisLine C L zero X (linear X) (avoid X)
  have fac (X : Over (Spec (.of K))) (z : X ⟶ Q484.Mixed.schemeTorus K Unit) :
      (A X z).val.left ≫ (picIdealInc C L zero).left =
        homOfVector (X.hom ≫ p) (fun _ : Unit =>
          (pointEquiv K Unit X z ()).val * X.hom.appTop d.val) ≫ inc o :=
    (picIdealAxisLine_fac C L zero X (linear X) (avoid X) z).trans (calcLine X _)
  have mul (X : Over (Spec (.of K))) (y z : X ⟶ Q484.Mixed.schemeTorus K Unit) :
      (A X (y*z)).val = (A X y).val * (A X z).val := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (picIdealInc C L zero).left).mp
    rw [fac, picIdealAxisCoeff, Pi.mul_apply, Units.val_mul]
    have h := act X o o (X.hom ≫ p) (X.hom ≫ p) (A X y).val (A X z).val
      ((pointEquiv K Unit X y ()).val * X.hom.appTop d.val) (X.hom.appTop d.val)
      (pointEquiv K Unit X z ()) (fac X y) (hd X) (fac X z)
    rw [mul_comm (pointEquiv K Unit X y ()).val, mul_assoc]
    exact h.symm
  obtain ⟨axis,hi,sq,eq⟩ := picIdealNatural (picIdealProj C L zero) A
    (picIdealAxisLine_natural C L zero linear avoid nat) mul
  refine ⟨axis,hi,sq,?_⟩
  intro X z
  rw [eq]
  exact fac X z

#print axioms picGeoAxisActionKernel
end Q484.HeightFull


