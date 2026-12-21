import Q484.TenBridge.D11CMSpec23
import Q484.AddFibre.Generators

namespace Q484.TenBridge
open Q484.Geometry Q484.Local CategoryTheory AlgebraicGeometry
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
attribute [local instance] sectionAlgebra

variable {T : Over (Spec (.of Ω))} {a : Bool}

def d11CMglobal23 (f : T.left ⟶ Spec (.of (D11CMRing23 a)))
    (hf : f ≫ chartBase Ω (D11CMRing23 a) = T.hom) :
    D11CMRing23 a →ₐ[Ω] Γ(T.left, ⊤) where
  toRingHom := ((Scheme.ΓSpecIso (.of (D11CMRing23 a))).inv ≫ f.appTop).hom
  commutes' k := by
    rw [Q484.AddFibre.algebraMap_top]
    have h : (Scheme.ΓSpecIso (.of Ω)).inv ≫ T.hom.appTop =
        CommRingCat.ofHom (algebraMap Ω (D11CMRing23 a)) ≫
          (Scheme.ΓSpecIso (.of (D11CMRing23 a))).inv ≫ f.appTop := by
      rw [← hf, Scheme.Hom.comp_appTop, chartBase]
      rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
    exact (ConcreteCategory.congr_hom h k).symm

theorem d11CMglobal_spec23 (f : T.left ⟶ Spec (.of (D11CMRing23 a)))
    (hf : f ≫ chartBase Ω (D11CMRing23 a) = T.hom) :
    f = T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (d11CMglobal23 (T := T) (a := a) f hf).toRingHom) := by
  change f = T.left.toSpecΓ ≫ Spec.map
    ((Scheme.ΓSpecIso (.of (D11CMRing23 a))).inv ≫ f.appTop)
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
    Category.assoc, ← Scheme.isoSpec_Spec_inv]
  let X := Spec (.of (D11CMRing23 a))
  change f = f ≫ X.isoSpec.hom ≫ X.isoSpec.inv
  rw [Iso.hom_inv_id, Category.comp_id]

#print axioms d11CMglobal_spec23
end
end Q484.TenBridge
