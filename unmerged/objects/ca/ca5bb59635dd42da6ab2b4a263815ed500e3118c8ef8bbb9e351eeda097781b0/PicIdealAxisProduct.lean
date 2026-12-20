import Q484.HeightFull.PicIdealAxisLine
import Q484.SingleCrystal.WindowTorusLaw

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Q484.JointCrystal.WindowTorus Q484.Mixed
attribute [local instance] Q484.JointCrystal.WindowTorus.group
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
variable {K : Type} [Field K] (C : AbelianVariety K) (L : Over C.variety.left)
    (zero : C.variety.left ⟶ L.left) [IsClosedImmersion zero]
    [GrpObj (picIdealTotal C L zero)] (X : Over (Spec (.of K)))

theorem picIdealAxisCoeff (w z : X ⟶ schemeTorus K Unit) :
    pointEquiv K Unit X (w * z) = pointEquiv K Unit X w * pointEquiv K Unit X z := by
  change pointEquiv K Unit X (lift w z ≫ multiply K Unit) = _
  rw [Q484.JointCrystal.WindowTorus.mul_apply, lift_fst, lift_snd]

theorem picIdealAxisProduct
    (linear : Γ(X.left, ⊤) ≃
      {f : X.left ⟶ L.left // f ≫ L.hom = (1 : X ⟶ C.variety).left})
    (avoid : ∀ a, IsUnit a ↔ Set.range (linear a).val ⊆ (Set.range zero)ᶜ)
    (F : Γ(X.left, ⊤) →ₗ[Γ(X.left, ⊤)] Γ(X.left, ⊤) →ₗ[Γ(X.left, ⊤)] Γ(X.left, ⊤))
    (norm : F 1 1 = 1)
    (prod : ∀ (y z : X ⟶ picIdealTotal C L zero) a b,
      y.left ≫ (picIdealInc C L zero).left = (linear a).val →
      z.left ≫ (picIdealInc C L zero).left = (linear b).val →
      (y * z).left ≫ (picIdealInc C L zero).left = (linear (F a b)).val)
    (w z : X ⟶ schemeTorus K Unit) :
    (picIdealAxisLine C L zero X linear avoid (w*z)).val =
      (picIdealAxisLine C L zero X linear avoid w).val *
      (picIdealAxisLine C L zero X linear avoid z).val := by
  have hf (a b : Γ(X.left, ⊤)) : F a b = a * b := by
    calc
      _ = F (a • (1 : Γ(X.left, ⊤))) (b • (1 : Γ(X.left, ⊤))) := by simp
      _ = _ := by rw [map_smul F,LinearMap.smul_apply,map_smul (F 1),norm]; simp
  apply Over.OverMorphism.ext
  apply (cancel_mono (picIdealInc C L zero).left).mp
  rw [picIdealAxisLine_fac, picIdealAxisCoeff, Pi.mul_apply, Units.val_mul]
  exact (prod _ _ _ _ (picIdealAxisLine_fac C L zero X linear avoid w)
    (picIdealAxisLine_fac C L zero X linear avoid z)) |>.trans
      (congrArg (fun t => (linear t).val) (hf _ _)) |>.symm

#print axioms picIdealAxisProduct
end Q484.HeightFull

