import Q484.HeightFull.PicIdealNatural
import Q484.HeightFull.PicIdealScalarBundle
import Q484.HeightFull.PicIdealExtension
import Q484.Geometry.MonHom
import Q484.HeightFull.ActionPolarKernel
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
open Q484.Height.IntegralTorus Q484.Height Q484.AddChange Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {K : Type} [Field K] [GrpObj (Q484.Mixed.schemeTorus K Unit)]
local notation "S" => Over (Spec (CommRingCat.of K))
local notation "D" => Q484.Mixed.schemeTorus K Unit

open Q484.AddSection Q484.AddGraph Q484.Main Q484.Curve
variable [Algebra K ℂ] {C : AbelianVariety K}
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))

theorem picIdealMilneLinear
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left) [IsClosedImmersion zero]
    (vec : ∀ a : E, (ℂ →ₗ[ℂ] ℂ) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    [GrpObj (picIdealTotal C L zero)] [IsCommMonObj (picIdealTotal C L zero)]
    [IsMonHom (picIdealProj C L zero)]
    (axis : ∀ X : S, (X ⟶ D) ≃ {y : X ⟶ picIdealTotal C L zero // y ≫ picIdealProj C L zero = 1})
    (nat : ∀ (X Y : S) (g : Y ⟶ X) (z : X ⟶ D),
      (axis Y (g ≫ z)).val = g ≫ (axis X z).val)
    (mul : ∀ (X : S) (w z : X ⟶ D),
      (axis X (w*z)).val = (axis X w).val * (axis X z).val)
    (model : ∀ a : E, ∃ (M N U : Type) (_ : AddCommGroup M) (_ : AddCommGroup N)
      (_ : AddCommGroup U) (_ : Module Γ(Spec (CommRingCat.of ℂ), ⊤) M) (_ : Module Γ(Spec (CommRingCat.of ℂ), ⊤) N) (_ : Module Γ(Spec (CommRingCat.of ℂ), ⊤) U)
      (b : M ≃ₗ[Γ(Spec (CommRingCat.of ℂ), ⊤)] Γ(Spec (CommRingCat.of ℂ), ⊤)) (c : N ≃ₗ[Γ(Spec (CommRingCat.of ℂ), ⊤)] Γ(Spec (CommRingCat.of ℂ), ⊤))
      (rep : (M →ₗ[Γ(Spec (CommRingCat.of ℂ), ⊤)] N) ≃ PicGeoPt L.hom a.toMul.left)
      (F : (M →ₗ[Γ(Spec (CommRingCat.of ℂ), ⊤)] N) →ₗ[Γ(Spec (CommRingCat.of ℂ), ⊤)] U →ₗ[Γ(Spec (CommRingCat.of ℂ), ⊤)] (M →ₗ[Γ(Spec (CommRingCat.of ℂ), ⊤)] N)) (u : U),
      vec a = (picGeoFiber picGeoComplexRing b c).symm.trans rep ∧
      (∀ v, F v u = v) ∧
      ∀ (y : schemePoints (picIdealTotal C L zero) (Over.mk (fieldSpecMap K ℂ))) v, y.toMul.left ≫ (picIdealInc C L zero).left = (rep v).val → ∀ l : ℂˣ,
        (y.toMul * (axis _ (unitPoint K ℂ Unit (fun _ => Additive.ofMul l))).val).left ≫ (picIdealInc C L zero).left =
          (rep (F v (picGeoComplexRing.symm (l : ℂ) • u))).val) :
    PicIdealMilne (C:=C) L zero vec := by
  obtain ⟨inc,hi,sq,fac⟩ := picIdealNatural (picIdealProj C L zero) axis nat mul
  refine ⟨inferInstance,inferInstance,inferInstance,inc,hi,sq,?_⟩
  apply picIdealScalarBundle (π:=picIdealProj C L zero) inc L (picIdealInc C L zero) vec
  intro a
  obtain ⟨M,N,U,am,an,au,mm,mn,mu,b,c,rep,F,u,hv,norm,act⟩ := model a
  refine ⟨M,N,U,am,an,au,mm,mn,mu,b,c,rep,F,u,hv,norm,?_⟩
  intro y v h l
  rw [fac]
  exact act y v h l
#print axioms picIdealMilneLinear
end Q484.HeightFull
