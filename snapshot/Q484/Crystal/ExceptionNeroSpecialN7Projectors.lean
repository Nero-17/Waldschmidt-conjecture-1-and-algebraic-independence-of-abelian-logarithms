import Q484.Crystal.ExceptionNeroSpecialN7Andre

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 2600000

theorem specialN7Projectors {L : Type} [Field L]
    (A : Over (Spec (.of L))) [GrpObj A] :
    let e₁ := fst A A ≫ lift (𝟙 A) (1 : A ⟶ A)
    let e₂ := snd A A ≫ lift (1 : A ⟶ A) (𝟙 A)
    lift ((e₁ ≫ fst A A) * (e₂ ≫ fst A A))
      ((e₁ ≫ snd A A) * (e₂ ≫ snd A A)) = 𝟙 (A ⊗ A) := by
  dsimp only
  simp only [Category.assoc, lift_fst, lift_snd, Category.comp_id, comp_one]
  show lift (fst A A * (1 : A ⊗ A ⟶ A)) ((1 : A ⊗ A ⟶ A) * snd A A) = 𝟙 (A ⊗ A)
  rw [mul_one (fst A A), one_mul (snd A A), lift_fst_snd]

theorem specialN7ProjectorsEnd {G D : Type} [AddCommGroup G] [Ring D]
    (S : Subring (AddMonoid.End (G × G))) (inclEnd : S →+* D)
    (e₁ e₂ : S)
    (h₁ : ∀ x y, e₁.val (x,y) = (x,0))
    (h₂ : ∀ x y, e₂.val (x,y) = (0,y)) :
    inclEnd e₁ + inclEnd e₂ = 1 := by
  have h : e₁ + e₂ = 1 := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    rintro ⟨x,y⟩
    change e₁.val (x,y) + e₂.val (x,y) = (x,y)
    rw [h₁,h₂]
    exact Prod.ext (add_zero x) (zero_add y)
  rw [← map_add, h, map_one]

#print axioms specialN7Projectors
#print axioms specialN7ProjectorsEnd
end Q484.Crystal.NeroFirstCopy
