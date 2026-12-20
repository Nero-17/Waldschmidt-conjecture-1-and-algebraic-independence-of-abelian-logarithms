import Mathlib

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem pullback_group {T : Scheme.{0}} {Y Z S B : Over T}
    [GrpObj Z] [GrpObj S] [GrpObj B] [IsCommMonObj Z] [IsCommMonObj S]
    {π : Z ⟶ B} {f : S ⟶ B} [IsMonHom π] [IsMonHom f]
    {p : Y ⟶ Z} {q : Y ⟶ S} (sq : IsPullback p q π f) :
    ∃ _ : GrpObj Y, IsCommMonObj Y ∧ IsMonHom p ∧ IsMonHom q := by
  have ho : (1 : 𝟙_ (Over T) ⟶ Z) ≫ π = (1 : 𝟙_ (Over T) ⟶ S) ≫ f := by
    rw [MonObj.one_comp, MonObj.one_comp]
  have hm : ((fst Y Y ≫ p) * (snd Y Y ≫ p)) ≫ π = ((fst Y Y ≫ q) * (snd Y Y ≫ q)) ≫ f := by
    simp only [MonObj.mul_comp, Category.assoc, sq.w]
  have hv : p⁻¹ ≫ π = q⁻¹ ≫ f := by
    change IsMonHom.monoidHom π Y p⁻¹ = IsMonHom.monoidHom f Y q⁻¹
    rw [map_inv, map_inv]
    exact congrArg Inv.inv sq.w
  let u := sq.lift _ _ ho
  let m := sq.lift _ _ hm
  let v := sq.lift _ _ hv
  have ub : u ≫ p = 1 := sq.lift_fst _ _ ho
  have uc : u ≫ q = 1 := sq.lift_snd _ _ ho
  have mb : m ≫ p = (fst Y Y ≫ p) * (snd Y Y ≫ p) := sq.lift_fst _ _ hm
  have mc : m ≫ q = (fst Y Y ≫ q) * (snd Y Y ≫ q) := sq.lift_snd _ _ hm
  have vb : v ≫ p = p⁻¹ := sq.lift_fst _ _ hv
  have vc : v ≫ q = q⁻¹ := sq.lift_snd _ _ hv
  letI : GrpObj Y := {
    one := u
    mul := m
    inv := v
    one_mul := by
      apply sq.hom_ext
      · simp [ub, mb, vb, MonObj.comp_mul, leftUnitor_hom]
      · simp [uc, mc, vc, MonObj.comp_mul, leftUnitor_hom]
    mul_one := by
      apply sq.hom_ext
      · simp [ub, mb, vb, MonObj.comp_mul, rightUnitor_hom]
      · simp [uc, mc, vc, MonObj.comp_mul, rightUnitor_hom]
    mul_assoc := by
      apply sq.hom_ext
      · simp [ub, mb, vb, MonObj.comp_mul, _root_.mul_assoc]
      · simp [uc, mc, vc, MonObj.comp_mul, _root_.mul_assoc]
    left_inv := by
      apply sq.hom_ext
      · simp [ub, mb, vb, MonObj.comp_mul]
      · simp [uc, mc, vc, MonObj.comp_mul]
    right_inv := by
      apply sq.hom_ext
      · simp [ub, mb, vb, MonObj.comp_mul]
      · simp [uc, mc, vc, MonObj.comp_mul]
  }
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · constructor
    apply sq.hom_ext
    · change (_ ≫ m) ≫ p = m ≫ p
      simp [mb, MonObj.comp_mul, _root_.mul_comm]
    · change (_ ≫ m) ≫ q = m ≫ q
      simp [mc, MonObj.comp_mul, _root_.mul_comm]
  · constructor
    · change u ≫ p = _
      rw [MonObj.one_eq_one]
      exact ub
    · change m ≫ p = _
      rw [MonObj.mul_eq_mul, MonObj.comp_mul]
      simp [mb]
  · constructor
    · change u ≫ q = _
      rw [MonObj.one_eq_one]
      exact uc
    · change m ≫ q = _
      rw [MonObj.mul_eq_mul, MonObj.comp_mul]
      simp [mc]

end Q484.Height
