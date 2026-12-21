import Mathlib
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
set_option maxHeartbeats 2400000

theorem actionRankPiGroup (I : Type) [Finite I] {T : Scheme.{0}}
    (Y : Over T) [GrpObj Y] [IsCommMonObj Y] :
    ∃ _ : GrpObj (∏ᶜ fun _ : I => Y), IsCommMonObj (∏ᶜ fun _ : I => Y) ∧
      ∀ i, IsMonHom (Pi.π (fun _ : I => Y) i) := by
  let Z := ∏ᶜ fun _ : I => Y
  let a := Pi.π (fun _ : I => Y)
  have ext {U : Over T} {x z : U ⟶ Z} (h : ∀ i, x ≫ a i = z ≫ a i) : x = z :=
    Pi.hom_ext _ _ h
  have lift {U : Over T} (x : I → (U ⟶ Y)) : ∃ r : U ⟶ Z, ∀ i, r ≫ a i = x i :=
    ⟨Pi.lift (f := fun _ : I => Y) x, fun i => Pi.lift_comp_π _ i⟩
  obtain ⟨o,oa⟩ := lift (fun _ => (1 : 𝟙_ (Over T) ⟶ Y))
  obtain ⟨m,ma⟩ := lift (fun i => (fst Z Z ≫ a i) * (snd Z Z ≫ a i))
  obtain ⟨w,wa⟩ := lift (fun i => (a i)⁻¹)
  letI : GrpObj Z := {
    one := o
    mul := m
    inv := w
    one_mul := by
      apply ext
      intro i
      simp [oa,ma,wa,MonObj.comp_mul,leftUnitor_hom]
    mul_one := by
      apply ext
      intro i
      simp [oa,ma,wa,MonObj.comp_mul,rightUnitor_hom]
    mul_assoc := by
      apply ext
      intro i
      simp [oa,ma,wa,MonObj.comp_mul,_root_.mul_assoc]
    left_inv := by
      apply ext
      intro i
      simp [oa,ma,wa,MonObj.comp_mul]
    right_inv := by
      apply ext
      intro i
      simp [oa,ma,wa,MonObj.comp_mul]
  }
  refine ⟨(inferInstance : GrpObj Z), ?_, ?_⟩
  · constructor
    apply ext
    intro i
    change ((β_ Z Z).hom ≫ m) ≫ a i = m ≫ a i
    simp [ma,MonObj.comp_mul,_root_.mul_comm]
  · intro i
    constructor
    · change o ≫ a i = _
      rw [MonObj.one_eq_one]
      exact oa i
    · change m ≫ a i = _
      rw [MonObj.mul_eq_mul,MonObj.comp_mul]
      exact (ma i).trans (by simp [a,Z])

noncomputable def actionRankPi (I : Type) [Finite I] {T : Scheme.{0}}
    (Y : Over T) [GrpObj Y] [IsCommMonObj Y] : GrpObj (∏ᶜ fun _ : I => Y) :=
  (actionRankPiGroup I Y).choose

theorem actionRankPi_comm (I : Type) [Finite I] {T : Scheme.{0}}
    (Y : Over T) [GrpObj Y] [IsCommMonObj Y] :
    letI := actionRankPi I Y
    IsCommMonObj (∏ᶜ fun _ : I => Y) :=
  (actionRankPiGroup I Y).choose_spec.1

theorem actionRankPi_hom (I : Type) [Finite I] {T : Scheme.{0}}
    (Y : Over T) [GrpObj Y] [IsCommMonObj Y] :
    letI := actionRankPi I Y
    ∀ i, IsMonHom (Pi.π (fun _ : I => Y) i) :=
  (actionRankPiGroup I Y).choose_spec.2

theorem actionRankPi_iso (I : Type) [Finite I] {T : Scheme.{0}} (Y : Over T) :
    IsIso (Pi.lift (f := fun _ : I => Y) (Pi.π (fun _ : I => Y))) := by
  have h : Pi.lift (f := fun _ : I => Y) (Pi.π (fun _ : I => Y)) =
      𝟙 (∏ᶜ fun _ : I => Y) := by
    apply Pi.hom_ext
    intro i
    rw [Pi.lift_comp_π, Category.id_comp]
  rw [h]
  infer_instance

#print axioms actionRankPiGroup
#print axioms actionRankPi_iso
end Q484.HeightFull
