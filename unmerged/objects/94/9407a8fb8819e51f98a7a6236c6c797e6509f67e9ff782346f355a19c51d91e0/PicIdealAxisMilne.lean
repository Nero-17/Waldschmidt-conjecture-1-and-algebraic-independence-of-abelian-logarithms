import Q484.HeightFull.PicIdealAxisProduct
import Q484.HeightFull.PicIdealMilneLinear
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
open Q484.Height.IntegralTorus Q484.Height Q484.AddChange Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {K : Type} [Field K] 
local notation "S" => Over (Spec (CommRingCat.of K))
local notation "D" => Q484.Mixed.schemeTorus K Unit

open Q484.AddSection Q484.AddGraph Q484.Main Q484.Curve
variable [Algebra K ℂ] {C : AbelianVariety K}
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))

attribute [local instance] Q484.JointCrystal.WindowTorus.group
theorem picIdealAxisMilne
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left) [IsClosedImmersion zero]
    (vec : ∀ a : E, (ℂ →ₗ[ℂ] ℂ) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    [GrpObj (picIdealTotal C L zero)] [IsCommMonObj (picIdealTotal C L zero)]
    [IsMonHom (picIdealProj C L zero)]

    (linear : ∀ X : S, Γ(X.left, ⊤) ≃
      {f : X.left ⟶ L.left // f ≫ L.hom = (1 : X ⟶ C.variety).left})
    (avoid : ∀ X a, IsUnit a ↔ Set.range (linear X a).val ⊆ (Set.range zero)ᶜ)
    (nat : ∀ (X Y : S) (g : Y ⟶ X) (a : Γ(X.left, ⊤)),
      (linear Y (g.left.appTop a)).val = g.left ≫ (linear X a).val)
    (prod : ∀ X : S, ∃ F : Γ(X.left, ⊤) →ₗ[Γ(X.left, ⊤)] Γ(X.left, ⊤) →ₗ[Γ(X.left, ⊤)] Γ(X.left, ⊤),
      F 1 1 = 1 ∧ ∀ (y z : X ⟶ picIdealTotal C L zero) a b,
      y.left ≫ (picIdealInc C L zero).left = (linear X a).val →
      z.left ≫ (picIdealInc C L zero).left = (linear X b).val →
      (y * z).left ≫ (picIdealInc C L zero).left = (linear X (F a b)).val)
    (model : ∀ a : E, ∃ (M N U : Type) (_ : AddCommGroup M) (_ : AddCommGroup N)
      (_ : AddCommGroup U) (_ : Module Γ(Spec (CommRingCat.of ℂ), ⊤) M) (_ : Module Γ(Spec (CommRingCat.of ℂ), ⊤) N) (_ : Module Γ(Spec (CommRingCat.of ℂ), ⊤) U)
      (b : M ≃ₗ[Γ(Spec (CommRingCat.of ℂ), ⊤)] Γ(Spec (CommRingCat.of ℂ), ⊤)) (c : N ≃ₗ[Γ(Spec (CommRingCat.of ℂ), ⊤)] Γ(Spec (CommRingCat.of ℂ), ⊤))
      (rep : (M →ₗ[Γ(Spec (CommRingCat.of ℂ), ⊤)] N) ≃ PicGeoPt L.hom a.toMul.left)
      (F : (M →ₗ[Γ(Spec (CommRingCat.of ℂ), ⊤)] N) →ₗ[Γ(Spec (CommRingCat.of ℂ), ⊤)] U →ₗ[Γ(Spec (CommRingCat.of ℂ), ⊤)] (M →ₗ[Γ(Spec (CommRingCat.of ℂ), ⊤)] N)) (u : U),
      vec a = (picGeoFiber picGeoComplexRing b c).symm.trans rep ∧
      (∀ v, F v u = v) ∧
      ∀ (y : schemePoints (picIdealTotal C L zero) (Over.mk (fieldSpecMap K ℂ))) v, y.toMul.left ≫ (picIdealInc C L zero).left = (rep v).val → ∀ l : ℂˣ,
        ∀ z : Over.mk (fieldSpecMap K ℂ) ⟶ picIdealTotal C L zero,
          z.left ≫ (picIdealInc C L zero).left = (linear _ (Q484.JointCrystal.WindowTorus.pointEquiv K Unit _ (unitPoint K ℂ Unit (fun _ => Additive.ofMul l)) ()).val).val →
        (y.toMul * z).left ≫ (picIdealInc C L zero).left =
          (rep (F v (picGeoComplexRing.symm (l : ℂ) • u))).val) :

    PicIdealMilne (C:=C) L zero vec := by
  refine picIdealMilneLinear L zero vec
    (fun X => picIdealAxisLine C L zero X (linear X) (avoid X))
    (picIdealAxisLine_natural C L zero linear avoid nat) ?_ ?_
  · intro X
    obtain ⟨F,hF,hm⟩ := prod X
    exact picIdealAxisProduct C L zero X (linear X) (avoid X) F hF hm
  intro a
  obtain ⟨M,N,U,am,an,au,mm,mn,mu,b,c,rep,F,u,hv,norm,act⟩ := model a
  refine ⟨M,N,U,am,an,au,mm,mn,mu,b,c,rep,F,u,hv,norm,?_⟩
  intro y v h l
  exact act y v h l _ (picIdealAxisLine_fac C L zero _ _ _ _)
#print axioms picIdealAxisMilne
end Q484.HeightFull
