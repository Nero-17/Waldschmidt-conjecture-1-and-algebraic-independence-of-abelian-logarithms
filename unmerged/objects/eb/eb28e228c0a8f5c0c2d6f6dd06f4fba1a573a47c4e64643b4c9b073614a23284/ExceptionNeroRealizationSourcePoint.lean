import Q484.Crystal.ExceptionNeroRealizationSourceOriented
import Q484.Crystal.ExceptionNeroRealizationSourceFactors
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
open Q484.Geometry Q484.Readout Q484.Division Q484.Height Q484.JointCrystal
open Q484.Quant Q484.Mixed Q484.OneEquation Q484.Scales Filter WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

theorem sourcePointClosed {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    (W : WeierstrassCurve.Affine K) (n : ℕ) :
    let H := markedStabilizer K L n (0 : Point (W.baseChange L))
    (IntermediateField.fixedField H).fixingSubgroup = H := by
  intro H
  apply le_antisymm
  · intro gal h
    have he := (IntermediateField.mem_fixingSubgroup_iff _ _).mp h
    apply mem_markedStabilizer.mpr
    intro P hp
    cases P with
    | zero => rfl
    | some x y hx =>
      have hxy (τ : L ≃ₐ[K] L) (ht : τ ∈ H) : τ x = x ∧ τ y = y := by
        have e := (mem_markedStabilizer.mp ht) (Point.some x y hx) hp
        change Point.some (τ x) (τ y) ((W.baseChange_nonsingular τ.toAlgHom.injective x y).mpr hx) =
          Point.some x y hx at e
        exact Point.some.inj e
      change Point.some (gal x) (gal y) ((W.baseChange_nonsingular gal.toAlgHom.injective x y).mpr hx) =
        Point.some x y hx
      have liftEq {u v : L} (hu : (W.baseChange L).Nonsingular u v)
          (h : u = x ∧ v = y) : Point.some u v hu = Point.some x y hx := by
        obtain ⟨rfl, rfl⟩ := h
        rfl
      apply liftEq
      exact ⟨he x ((IntermediateField.mem_fixedField_iff H x).mpr fun τ ht => (hxy τ ht).1),
        he y ((IntermediateField.mem_fixedField_iff H y).mpr fun τ ht => (hxy τ ht).2)⟩
  · intro gal h
    apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    intro x hx
    exact (IntermediateField.mem_fixedField_iff H x).mp hx gal h

end Q484.Crystal.NeroFirstCopy

