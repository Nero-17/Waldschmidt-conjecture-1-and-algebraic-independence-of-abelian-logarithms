import Q484.HeightFull.PicIdealScalar
import Q484.HeightFull.PicGeoScalar
import Q484.HeightFull.PicIdealBundle

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency true
variable {K : Type} [Field K] [Algebra K ℂ]
    {C : AbelianVariety K} {T : Over (Spec (CommRingCat.of K))} [GrpObj T]
    [IsCommMonObj T]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))
local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))
attribute [local instance] sectionAlgebra
theorem picIdealScalarBundle {π : T ⟶ C.variety} [IsMonHom π]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (inc : schemeTorus K Unit ⟶ T)
    (L : Over C.variety.left) (i : Over.mk π.left ⟶ L)
    (vec : ∀ a : E, (ℂ →ₗ[ℂ] ℂ) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    (model : ∀ a : E, ∃ (M N U : Type) (_ : AddCommGroup M) (_ : AddCommGroup N)
      (_ : AddCommGroup U) (_ : Module Γ(Spec (CommRingCat.of ℂ), ⊤) M) (_ : Module Γ(Spec (CommRingCat.of ℂ), ⊤) N) (_ : Module Γ(Spec (CommRingCat.of ℂ), ⊤) U)
      (b : M ≃ₗ[Γ(Spec (CommRingCat.of ℂ), ⊤)] Γ(Spec (CommRingCat.of ℂ), ⊤)) (c : N ≃ₗ[Γ(Spec (CommRingCat.of ℂ), ⊤)] Γ(Spec (CommRingCat.of ℂ), ⊤))
      (rep : (M →ₗ[Γ(Spec (CommRingCat.of ℂ), ⊤)] N) ≃ PicGeoPt L.hom a.toMul.left)
      (F : (M →ₗ[Γ(Spec (CommRingCat.of ℂ), ⊤)] N) →ₗ[Γ(Spec (CommRingCat.of ℂ), ⊤)] U →ₗ[Γ(Spec (CommRingCat.of ℂ), ⊤)] (M →ₗ[Γ(Spec (CommRingCat.of ℂ), ⊤)] N)) (u : U),
      vec a = (picGeoFiber picGeoComplexRing b c).symm.trans rep ∧
      (∀ v, F v u = v) ∧
      ∀ (y : G) v, y.toMul.left ≫ i.left = (rep v).val → ∀ l : ℂˣ,
        (y.toMul * (unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc)).left ≫ i.left =
          (rep (F v (picGeoComplexRing.symm (l : ℂ) • u))).val) :
    ∀ y : G, ∀ (a : E) (v : ℂ →ₗ[ℂ] ℂ),
      y.toMul.left ≫ i.left = (vec a v).val → ∀ l : ℂˣ,
      (y.toMul * (unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc)).left ≫ i.left =
        (vec a ((l : ℂ) • v)).val := by
  intro y a v h l
  obtain ⟨M,N,U,am,an,au,mm,mn,mu,b,c,rep,F,u,hv,norm,mul⟩ := model a
  rw [hv] at h ⊢
  refine (mul y ((picGeoFiber picGeoComplexRing b c).symm v) h l).trans ?_
  refine Eq.trans ?_ (congrArg Subtype.val (picGeoScalar picGeoComplexRing b c rep (l : ℂ) v)).symm
  exact congrArg (fun w => (rep w).val)
    (picIdealScalar F u norm _ (Units.map picGeoComplexRing.symm.toRingHom.toMonoidHom l))
#print axioms picIdealScalarBundle
end Q484.HeightFull
