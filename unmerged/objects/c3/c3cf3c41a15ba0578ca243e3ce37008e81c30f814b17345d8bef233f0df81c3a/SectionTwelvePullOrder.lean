import Q484.Curve.SectionTwelvePullGerm

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry TopologicalSpace
open scoped CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [IsAlgClosed k]
    (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField

variable [Algebra k C.left.functionField] [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), IsScalarTower k (stollStalk C x) C.left.functionField]
    (hxC : topologicalKrullDim C.left ≤ 1)
    (π : ∀ x : (fieldSource k ⟶ C), stollStalk C x) (irr : ∀ x, Irreducible (π x))
local notation "divC" => stollPrincipal C hxC π irr

/-- Local expression for the pullback divisor in every basis frame,
including at points where several basis sections are nonvanishing. -/
theorem sectionTwelvePullOrder {J : Type} (v : Pts → J → k) (w : J → F)
    (chart : ∀ x i, v x i ≠ 0 → w i ≠ 0 ∧ ∀ j, ∃ u : stollStalk C x,
      algebraMap (stollStalk C x) F u = w j / w i ∧ stollResidue C x u = v x j / v x i)
    (R : Pts →₀ ℤ)
    (frame : ∀ x, ∃ i, v x i ≠ 0 ∧ ∃ h : w i ≠ 0,
      R x = divC (Units.mk0 (w i) h)⁻¹ x)
    (x : Pts) (i : J) (hi : v x i ≠ 0) :
    R x = divC (Units.mk0 (w i) (chart x i hi).1)⁻¹ x := by
  obtain ⟨b,hb,wb,eq⟩ := frame x
  obtain ⟨u,hu,hres⟩ := (chart x b hb).2 i
  have sur : Function.Surjective (stollResidue C x).toRingHom := fun a =>
    ⟨algebraMap k (stollStalk C x) a,(stollResidue C x).commutes a⟩
  letI := IsLocalHom.of_surjective (stollResidue C x).toRingHom sur
  have unit : IsUnit u := isUnit_of_map_unit (stollResidue C x).toRingHom u
    (isUnit_iff_ne_zero.mpr (hres.symm ▸ div_ne_zero hi hb))
  let r := Units.mk0 (w i) (chart x i hi).1
  let s := Units.mk0 (w b) wb
  have h := stollPrincipal_normalized C hxC π irr x unit.unit 0 (s⁻¹ * r) (by
    rw [pow_zero,mul_one,IsUnit.unit_spec,hu,div_eq_mul_inv,mul_comm]
    rfl)
  have he : divC s⁻¹ = divC (s⁻¹ * r) + divC r⁻¹ := by
    rw [← stollPrincipal_mul,mul_assoc,mul_inv_cancel, mul_one]
  change R x = divC r⁻¹ x
  rw [eq]
  change divC s⁻¹ x = _
  rw [he,Finsupp.add_apply,h,Nat.cast_zero,zero_add]

end Q484.Curve

