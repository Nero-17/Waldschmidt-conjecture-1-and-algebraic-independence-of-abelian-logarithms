import Q484.HeightFull.LineProduct

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem lineProduct_group {S : Scheme.{0}} {X Z : Over S} {J : Type}
    (π : X ⟶ Z) (L : J → Over Z.left) (lp : ∀ j, Over.mk π.left ⟶ L j)
    (lf : Limits.IsLimit (Limits.Fan.mk (f := L) (Over.mk π.left) lp))
    [GrpObj Z] [IsCommMonObj Z] [∀ j, GrpObj (lineFactor Z (L j))]
    [∀ j, IsCommMonObj (lineFactor Z (L j))] [∀ j, IsMonHom (lineProjection Z (L j))] :
    ∃ _ : GrpObj X, IsCommMonObj X ∧ IsMonHom π ∧ ∀ j, IsMonHom (lineComponent π (lp j)) := by
  obtain ⟨u, ub, uc⟩ := lineProduct_lift π L lp lf (1 : 𝟙_ (Over S) ⟶ Z)
    (fun _ => 1) (fun j => MonObj.one_comp _)
  obtain ⟨m, mb, mc⟩ := lineProduct_lift π L lp lf
    ((fst X X ≫ π) * (snd X X ≫ π))
    (fun j => (fst X X ≫ lineComponent π (lp j)) * (snd X X ≫ lineComponent π (lp j)))
    (by intro j; simp [MonObj.mul_comp, lineComponent_projection])
  obtain ⟨v, vb, vc⟩ := lineProduct_lift π L lp lf π⁻¹
    (fun j => (lineComponent π (lp j))⁻¹) (by
      intro j
      change IsMonHom.monoidHom (lineProjection Z (L j)) _ (lineComponent π (lp j))⁻¹ = _
      rw [map_inv]
      exact congrArg Inv.inv (lineComponent_projection π (lp j)))
  letI : GrpObj X := {
    one := u
    mul := m
    inv := v
    one_mul := by
      apply lineProduct_ext π L lp lf
      · simp [ub, mb, vb, MonObj.comp_mul, leftUnitor_hom]
      · intro j
        simp [uc, mc, vc, MonObj.comp_mul, leftUnitor_hom]
    mul_one := by
      apply lineProduct_ext π L lp lf
      · simp [ub, mb, vb, MonObj.comp_mul, rightUnitor_hom]
      · intro j
        simp [uc, mc, vc, MonObj.comp_mul, rightUnitor_hom]
    mul_assoc := by
      apply lineProduct_ext π L lp lf
      · simp [ub, mb, vb, MonObj.comp_mul, _root_.mul_assoc]
      · intro j
        simp [uc, mc, vc, MonObj.comp_mul, _root_.mul_assoc]
    left_inv := by
      apply lineProduct_ext π L lp lf
      · simp [ub, mb, vb, MonObj.comp_mul]
      · intro j
        simp [uc, mc, vc, MonObj.comp_mul]
    right_inv := by
      apply lineProduct_ext π L lp lf
      · simp [ub, mb, vb, MonObj.comp_mul]
      · intro j
        simp [uc, mc, vc, MonObj.comp_mul]
  }
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · constructor
    apply lineProduct_ext π L lp lf
    · change (_ ≫ m) ≫ π = m ≫ π
      simp [mb, MonObj.comp_mul, _root_.mul_comm]
    · intro j
      change (_ ≫ m) ≫ lineComponent π (lp j) = m ≫ lineComponent π (lp j)
      simp [mc, MonObj.comp_mul, _root_.mul_comm]
  · constructor
    · change u ≫ π = _
      rw [MonObj.one_eq_one]
      exact ub
    · change m ≫ π = _
      rw [MonObj.mul_eq_mul, MonObj.comp_mul]
      simp [mb]
  · intro j
    constructor
    · change u ≫ lineComponent π (lp j) = _
      rw [MonObj.one_eq_one]
      exact uc j
    · change m ≫ lineComponent π (lp j) = _
      rw [MonObj.mul_eq_mul, MonObj.comp_mul]
      simp [mc]

end Q484.Height
