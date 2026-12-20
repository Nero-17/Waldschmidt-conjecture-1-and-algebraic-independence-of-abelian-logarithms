import Q484.SingleCrystal.WindowTorusPoints
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.JointCrystal.WindowTorus
open Q484.Mixed
noncomputable section
set_option maxHeartbeats 250000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
variable {K : Type} [Field K] {J : Type}
local notation "T" => schemeTorus K J
local notation "pts" => pointEquiv K J
variable {X : Over (Spec (.of K))}

def identityPoint (K J : Type) [Field K] : 𝟙_ (Over (Spec (.of K))) ⟶ schemeTorus K J :=
  (pointEquiv K J _).symm 1

def multiply (K J : Type) [Field K] : schemeTorus K J ⊗ schemeTorus K J ⟶ schemeTorus K J :=
  (pointEquiv K J _).symm (pointEquiv K J _ (fst _ _) * pointEquiv K J _ (snd _ _))

def inverse (K J : Type) [Field K] : schemeTorus K J ⟶ schemeTorus K J :=
  (pointEquiv K J _).symm (pointEquiv K J _ (𝟙 _))⁻¹

@[simp] theorem one_apply (f : X ⟶ 𝟙_ (Over (Spec (.of K)))) :
    pts X (f ≫ identityPoint K J) = 1 := by
  funext j
  rw [natural, identityPoint, Equiv.apply_symm_apply]
  exact map_one _

@[simp] theorem mul_apply (f : X ⟶ T ⊗ T) :
    pts X (f ≫ multiply K J) = pts X (f ≫ fst _ _) * pts X (f ≫ snd _ _) := by
  funext j
  rw [natural, multiply, Equiv.apply_symm_apply, Pi.mul_apply, Pi.mul_apply, natural, natural, map_mul]

@[simp] theorem inv_apply (f : X ⟶ T) :
    pts X (f ≫ inverse K J) = (pts X f)⁻¹ := by
  funext j
  rw [natural, inverse, Equiv.apply_symm_apply, Pi.inv_apply, map_inv, ← natural, Category.comp_id]
  rfl

def group (K J : Type) [Field K] : GrpObj (schemeTorus K J) where
  one := identityPoint K J
  mul := multiply K J
  inv := inverse K J
  one_mul := by apply (pointEquiv K J _).injective; simp [leftUnitor_hom]
  mul_one := by apply (pointEquiv K J _).injective; simp [rightUnitor_hom]
  mul_assoc := by apply (pointEquiv K J _).injective; simp [associator_hom, _root_.mul_assoc]
  left_inv := by apply (pointEquiv K J _).injective; simp only [mul_apply, lift_fst, lift_snd, inv_apply, one_apply]; simp [identityPoint]
  right_inv := by apply (pointEquiv K J _).injective; simp only [mul_apply, lift_fst, lift_snd, inv_apply, one_apply]; simp [identityPoint]

attribute [local instance] group
theorem comm (K J : Type) [Field K] : IsCommMonObj (schemeTorus K J) := by
  constructor
  change _ ≫ multiply K J = multiply K J
  apply (pointEquiv K J _).injective
  rw [mul_apply]
  simp [multiply, _root_.mul_comm]

#print axioms group
#print axioms comm
end
end Q484.JointCrystal.WindowTorus


