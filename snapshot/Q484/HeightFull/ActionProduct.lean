import Q484.HeightFull.ActionProductLift
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {K I : Type} [Field K] [LinearOrder I] [Fintype I]
    {B G : Over (Spec (.of K))} {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow f))
local notation "bπ" => (fun i => u ≫ Pi.π (fun _ : I => B) i)
local notation "sπ" => (fun j => v ≫ Pi.π S j)

variable [GrpObj B] [IsCommMonObj B] [∀ j, GrpObj (S j)]
  [∀ j, IsCommMonObj (S j)] [∀ j, IsMonHom (f j)]
include sq in
theorem actionProduct_group :
    ∃ _ : GrpObj G, IsCommMonObj G ∧ (∀ i, IsMonHom (bπ i)) ∧ ∀ j, IsMonHom (sπ j) := by
  let a := bπ
  let y := sπ
  have ext {T : Over (Spec (.of K))} {x z : T ⟶ G}
      (h : ∀ i, x ≫ a i = z ≫ a i) (k : ∀ j, x ≫ y j = z ≫ y j) :
      x = z := actionProduct_ext f u v sq h k
  have lift {T : Over (Spec (.of K))} (x : I → (T ⟶ B)) (z : ∀ j, T ⟶ S j)
      (h : ∀ j, z j ≫ f j = x j.val.1) :
      ∃ r : T ⟶ G, (∀ i, r ≫ a i = x i) ∧ ∀ j, r ≫ y j = z j :=
    actionProduct_lift f u v sq x z h
  have comp (j) : y j ≫ f j = a j.val.1 := actionProduct_comp f u v sq j
  obtain ⟨o,oa,oy⟩ := lift (fun _ => (1 : 𝟙_ (Over (Spec (.of K))) ⟶ B))
    (fun _ => 1) (fun j => MonObj.one_comp _)
  obtain ⟨m,ma,my⟩ := lift
    (fun i => (fst G G ≫ a i) * (snd G G ≫ a i))
    (fun j => (fst G G ≫ y j) * (snd G G ≫ y j))
    (by intro j; simp [MonObj.mul_comp,comp])
  obtain ⟨w,wa,wy⟩ := lift (fun i => (a i)⁻¹)
    (fun j => (y j)⁻¹) (by
      intro j
      change IsMonHom.monoidHom (f j) _ (y j)⁻¹ = _
      rw [map_inv]
      exact congrArg Inv.inv (comp j))
  letI : GrpObj G := {
    one := o
    mul := m
    inv := w
    one_mul := by
      apply ext
      · intro i
        simp [oa,ma,wa,MonObj.comp_mul,leftUnitor_hom]
      · intro j
        simp [oy,my,wy,MonObj.comp_mul,leftUnitor_hom]
    mul_one := by
      apply ext
      · intro i
        simp [oa,ma,wa,MonObj.comp_mul,rightUnitor_hom]
      · intro j
        simp [oy,my,wy,MonObj.comp_mul,rightUnitor_hom]
    mul_assoc := by
      apply ext
      · intro i
        simp [oa,ma,wa,MonObj.comp_mul,_root_.mul_assoc]
      · intro j
        simp [oy,my,wy,MonObj.comp_mul,_root_.mul_assoc]
    left_inv := by
      apply ext
      · intro i
        simp [oa,ma,wa,MonObj.comp_mul]
      · intro j
        simp [oy,my,wy,MonObj.comp_mul]
    right_inv := by
      apply ext
      · intro i
        simp [oa,ma,wa,MonObj.comp_mul]
      · intro j
        simp [oy,my,wy,MonObj.comp_mul]
  }
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · constructor
    apply ext
    · intro i
      change (_ ≫ m) ≫ a i = m ≫ a i
      simp [ma,MonObj.comp_mul,_root_.mul_comm]
    · intro j
      change (_ ≫ m) ≫ y j = m ≫ y j
      simp [my,MonObj.comp_mul,_root_.mul_comm]
  · intro i
    constructor
    · change o ≫ a i = _
      rw [MonObj.one_eq_one]
      exact oa i
    · change m ≫ a i = _
      rw [MonObj.mul_eq_mul,MonObj.comp_mul]
      exact (ma i).trans (by simp [a])
  · intro j
    constructor
    · change o ≫ y j = _
      rw [MonObj.one_eq_one]
      exact oy j
    · change m ≫ y j = _
      rw [MonObj.mul_eq_mul,MonObj.comp_mul]
      exact (my j).trans (by simp [y])

theorem actionProduct_exists :
    ∃ (X : Over (Spec (.of K))) (a : X ⟶ (∏ᶜ fun _ : I => B)) (y : X ⟶ (∏ᶜ S)),
    IsPullback a y (fibreBaseArrow I B) (fibreTupleArrow f) ∧
    ∃ _ : GrpObj X, IsCommMonObj X ∧
      (∀ i, IsMonHom (a ≫ Pi.π (fun _ : I => B) i)) ∧ ∀ j, IsMonHom (y ≫ Pi.π S j) := by
  have h := IsPullback.of_hasPullback (fibreBaseArrow I B) (fibreTupleArrow f)
  exact ⟨_,_,_,h,actionProduct_group f _ _ h⟩

#print axioms actionProduct_exists
end Q484.Height
