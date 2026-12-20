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

def sourceTorsionCoords {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    (W : WeierstrassCurve.Affine K) (n : ℕ) : Set L :=
  {z | ∃ x y : L, ∃ h : (W.baseChange L).Nonsingular x y,
    n • Point.some x y h = 0 ∧ (z = x ∨ z = y)}

theorem sourceCoordField {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    [IsGalois K L] (W : WeierstrassCurve.Affine K) (n : ℕ) :
    IntermediateField.fixedField (markedStabilizer K L n (0 : Point (W.baseChange L))) =
      IntermediateField.adjoin K (sourceTorsionCoords (L := L) W n) := by
  let D := IntermediateField.adjoin K (sourceTorsionCoords (L := L) W n)
  apply le_antisymm
  · intro z hz
    change z ∈ D
    rw [← InfiniteGalois.fixedField_fixingSubgroup D,IntermediateField.mem_fixedField_iff]
    intro gal hgal
    apply (IntermediateField.mem_fixedField_iff _ z).mp hz gal
    apply mem_markedStabilizer.mpr
    intro P hp
    rw [smul_zero] at hp
    cases P with
    | zero => rfl
    | some x y hx =>
      have he := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hgal
      have ex := he x (IntermediateField.subset_adjoin K _ ⟨x,y,hx,hp,Or.inl rfl⟩)
      have ey := he y (IntermediateField.subset_adjoin K _ ⟨x,y,hx,hp,Or.inr rfl⟩)
      change Point.some (gal x) (gal y) ((W.baseChange_nonsingular gal.toAlgHom.injective x y).mpr hx) =
        Point.some x y hx
      have liftEq {u v : L} (hu : (W.baseChange L).Nonsingular u v)
          (h : u = x ∧ v = y) : Point.some u v hu = Point.some x y hx := by
        obtain ⟨rfl,rfl⟩ := h
        rfl
      exact liftEq _ ⟨ex,ey⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro z ⟨x,y,hx,hp,hz⟩
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    intro τ ht
    have e := (mem_markedStabilizer.mp ht) (Point.some x y hx) (by rw [smul_zero]; exact hp)
    change Point.some (τ x) (τ y) ((W.baseChange_nonsingular τ.toAlgHom.injective x y).mpr hx) =
      Point.some x y hx at e
    rcases hz with rfl | rfl
    · exact (Point.some.inj e).1
    · exact (Point.some.inj e).2

#print axioms sourceCoordField
end Q484.Crystal.NeroFirstCopy
