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

theorem picIdealNatural {T B : S} [GrpObj B] [GrpObj T] (π : T ⟶ B)
    (axis : ∀ X : S, (X ⟶ D) ≃ {y : X ⟶ T // y ≫ π = 1})
    (nat : ∀ (X Y : S) (g : Y ⟶ X) (z : X ⟶ D),
      (axis Y (g ≫ z)).val = g ≫ (axis X z).val)
    (mul : ∀ (X : S) (w z : X ⟶ D),
      (axis X (w*z)).val = (axis X w).val * (axis X z).val) :
    ∃ (inc : D ⟶ T) (_ : IsMonHom inc), IsPullback inc (lineBase _) π 1 ∧
      ∀ (X : S) (z : X ⟶ D), z ≫ inc = (axis X z).val := by
  let inc := (axis D (𝟙 D)).val
  have he (X : S) (z : X ⟶ D) : z ≫ inc = (axis X z).val := by
    simpa only [Category.comp_id] using (nat D X z (𝟙 D)).symm
  have hi : IsMonHom inc := by
    apply isMonHom_of_additive
    intro X w z
    change (w.toMul * z.toMul) ≫ inc = (w.toMul ≫ inc) * (z.toMul ≫ inc)
    rw [he, he, he, mul]
  refine ⟨inc,hi,actionPolarPullback π inc (axis D (𝟙 D)).property ?_,he⟩
  intro X y hy
  refine ⟨(axis X).symm ⟨y,hy⟩,?_,?_⟩
  · change (axis X).symm ⟨y,hy⟩ ≫ inc = y
    rw [he,Equiv.apply_symm_apply]
  intro z hz
  apply (axis X).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext ((he X z).symm.trans hz)

#print axioms picIdealNatural

open Q484.AddSection Q484.AddGraph Q484.Main Q484.Curve
variable [Algebra K ℂ] {C : AbelianVariety K}
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))

theorem picIdealMilneOfAxis
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left) [IsClosedImmersion zero]
    (vec : ∀ a : E, (ℂ →ₗ[ℂ] ℂ) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    [GrpObj (picIdealTotal C L zero)] [IsCommMonObj (picIdealTotal C L zero)]
    [IsMonHom (picIdealProj C L zero)]
    (axis : ∀ X : S, (X ⟶ D) ≃ {y : X ⟶ picIdealTotal C L zero // y ≫ picIdealProj C L zero = 1})
    (nat : ∀ (X Y : S) (g : Y ⟶ X) (z : X ⟶ D),
      (axis Y (g ≫ z)).val = g ≫ (axis X z).val)
    (mul : ∀ (X : S) (w z : X ⟶ D),
      (axis X (w*z)).val = (axis X w).val * (axis X z).val)
    (act : ∀ y : schemePoints (picIdealTotal C L zero) (Over.mk (fieldSpecMap K ℂ)),
      ∀ (a : E) (v : ℂ →ₗ[ℂ] ℂ),
      y.toMul.left ≫ (picIdealInc C L zero).left = (vec a v).val → ∀ l : ℂˣ,
      (y.toMul * (axis _ (unitPoint K ℂ Unit (fun _ => Additive.ofMul l))).val).left ≫
        (picIdealInc C L zero).left = (vec a ((l : ℂ) • v)).val) :
    PicIdealMilne (C:=C) L zero vec := by
  obtain ⟨inc,hi,sq,fac⟩ := picIdealNatural (picIdealProj C L zero) axis nat mul
  refine ⟨inferInstance,inferInstance,inferInstance,inc,hi,sq,?_⟩
  intro y a v h l
  rw [fac]
  exact act y a v h l

#print axioms picIdealMilneOfAxis
end Q484.HeightFull
