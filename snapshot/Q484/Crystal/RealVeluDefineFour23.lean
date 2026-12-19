import Q484.Crystal.RealVeluFiniteN7

namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots Q484.CrystalFull Q484.Height Q484.Crystal
set_option maxHeartbeats 2500000

theorem firstDeuringRealVeluDefineFour23 {G D C : Type}
    [AddCommGroup G] [AddCommGroup D] [AddCommGroup C]
    (r : G →+ D) (src : D ≃+ C) (β : Fin 4 → C →+ C)
    (good : ∃ e : killedBy 4900 G ≃+ killedBy 4900 D, ∀ x, (e x).val = r x.val)
    (order : ∀ j, Nat.card (β j).ker = firstDenominator j ^ 2) :
    ∃ H : Fin 4 → AddSubgroup G,
      (∀ j x, x ∈ H j ↔ (4900 : ℕ) • x = 0 ∧ β j (src (r x)) = 0) ∧
      (∀ j, Finite (H j)) ∧
      (∀ j, Nat.card (H j) = firstDenominator j ^ 2) ∧
      ∀ j, ∃ f : H j ≃+ ((β j).comp src.toAddMonoidHom).ker,
        ∀ x, (f x).val = r x.val := by
  let H : Fin 4 → AddSubgroup G := fun j =>
    killedBy 4900 G ⊓ ((β j).comp src.toAddMonoidHom).ker.comap r
  have hH (j : Fin 4) (x : G) :
      x ∈ H j ↔ (4900 : ℕ) • x = 0 ∧ β j (src (r x)) = 0 := Iff.rfl
  have equiv := fun j => firstPeriodVeluKernelEquiv j r src (β j) (H j) (hH j) good (order j)
  have card (j : Fin 4) : Nat.card (H j) = firstDenominator j ^ 2 := by
    obtain ⟨f,_⟩ := equiv j
    let e : ((β j).comp src.toAddMonoidHom).ker ≃ (β j).ker :=
      { toFun := fun x => ⟨src x.val,x.property⟩
        invFun := fun x => ⟨src.symm x.val,by
          change β j (src (src.symm x.val)) = 0
          rw [src.apply_symm_apply]
          exact x.property⟩
        left_inv := fun x => Subtype.ext (src.symm_apply_apply x.val)
        right_inv := fun x => Subtype.ext (src.apply_symm_apply x.val) }
    exact (Nat.card_congr (f.toEquiv.trans e)).trans (order j)
  refine ⟨H,hH,?_,card,equiv⟩
  intro j
  have nz : firstDenominator j ^ 2 ≠ 0 := by fin_cases j <;> decide
  exact Nat.finite_of_card_ne_zero ((card j).trans_ne nz)

#print axioms firstDeuringRealVeluDefineFour23
end Q484.Crystal.NeroFirstCopy
