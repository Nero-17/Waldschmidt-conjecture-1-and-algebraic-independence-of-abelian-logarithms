import Q484.HeightFull.PicTotalGroup

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
universe v u
variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D] [BraidedCategory D]
  {G B T W : D} [GrpObj B]

def plus (m : G ⊗ G ⟶ G) (x y : T ⟶ G) := lift x y ≫ m

theorem plus_pre (m : G ⊗ G ⟶ G) (x y : T ⟶ G) (f : W ⟶ T) :
    f ≫ plus m x y = plus m (f ≫ x) (f ≫ y) := by
  unfold plus
  rw [← Category.assoc]
  congr 1
  ext <;> simp

theorem installGroup (π : G ⟶ B) (e : 𝟙_ D ⟶ G) (m : G ⊗ G ⟶ G) (n : G ⟶ G)
    (base : ∀ (Y : D) (x y : Y ⟶ G), plus m x y ≫ π = (x ≫ π) * (y ≫ π))
    (comm : ∀ (Y : D) (x y : Y ⟶ G), plus m x y = plus m y x)
    (assoc : ∀ (Y : D) (x y z : Y ⟶ G),
      plus m (plus m x y) z = plus m x (plus m y z))
    (left : ∀ {Y : D} (f : Y ⟶ 𝟙_ D) (x : Y ⟶ G), plus m (f ≫ e) x = x)
    (opp : plus m (𝟙 G) n = toUnit G ≫ e) :
    ∃ (_ : GrpObj G) (_ : IsCommMonObj G), IsMonHom π ∧
      (∀ (Y : D) (x y : Y ⟶ G), x * y = plus m x y) ∧
      (∀ (Y : D) (x : Y ⟶ G), x⁻¹ = x ≫ n) ∧
      (∀ (Y : D), (1 : Y ⟶ G) = toUnit Y ≫ e) := by
  have right {Y : D} (f : Y ⟶ 𝟙_ D) (x : Y ⟶ G) : plus m x (f ≫ e) = x :=
    (comm Y x _).trans (left f x)
  have act {Y : D} (f : Y ⟶ G ⊗ G) :
      f ≫ m = plus m (f ≫ fst G G) (f ≫ snd G G) := by
    unfold plus
    congr 1
    ext <;> simp
  letI : GrpObj G := {
    one := e
    mul := m
    inv := n
    one_mul := by rw [act]; simp [leftUnitor_hom,left]
    mul_one := by rw [act]; simp [rightUnitor_hom,right]
    mul_assoc := by
      rw [act,← Category.assoc,act]
      simp [act,plus_pre,assoc,associator_hom]
    left_inv := by rw [act]; simpa using (comm G n (𝟙 G)).trans opp
    right_inv := by rw [act]; simpa using opp }
  refine ⟨inferInstance,?_,?_,?_,?_,?_⟩
  · constructor
    change (β_ G G).hom ≫ m = m
    rw [act]
    have eq : plus m (fst G G) (snd G G) = m := by
      simpa using (act (𝟙 (G ⊗ G))).symm
    simpa using (comm _ (snd G G) (fst G G)).trans eq
  · constructor
    · change e ≫ π = _
      rw [MonObj.one_eq_one]
      apply mul_left_cancel (a := e ≫ π)
      have he : plus m e e = e := by simpa using left (𝟙 _) e
      rw [← base,he,mul_one]
    · change m ≫ π = _
      rw [MonObj.mul_eq_mul,MonObj.comp_mul]
      have h := base _ (fst G G) (snd G G)
      have eq : plus m (fst G G) (snd G G) = m := by
        simpa using (act (𝟙 (G ⊗ G))).symm
      rw [eq] at h
      exact h.trans (by simp)
  · intro Y x y
    rfl
  · intro Y x
    rfl
  · intro Y
    rfl

#print axioms installGroup
end
end Q484.HeightFull.ActualVectorAtlas
