import Mathlib
namespace Q484.Crystal

theorem exceptionNeroCubicSplit {a b k : ℕ} (h : a+b = 3*k) :
    ∃ e : Fin k → Fin 4, (∑ i, (e i).val) = a ∧ (∑ i, (3-(e i).val)) = b ∧
      ∀ (K : Type) [CommMonoid K] (x y : K),
        (∏ i, (x^(e i).val * y^(3-(e i).val))) = x^a * y^b := by
  induction k generalizing a b with
  | zero =>
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    refine ⟨Fin.elim0, ?_, ?_, ?_⟩ <;> simp [ha,hb]
  | succ k ih =>
    let r : Fin 4 := ⟨min a 3, by omega⟩
    have hr : r.val = min a 3 := rfl
    have ha : r.val + (a-r.val) = a := by omega
    have hb : (3-r.val) + (b-(3-r.val)) = b := by omega
    obtain ⟨e,ea,eb,ep⟩ := ih (a := a-r.val) (b := b-(3-r.val)) (by omega)
    refine ⟨Fin.cons r e, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simpa only [Fin.cons_zero,Fin.cons_succ,ea] using ha
    · rw [Fin.sum_univ_succ]
      simpa only [Fin.cons_zero,Fin.cons_succ,eb] using hb
    · intro K _ x y
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,ep K x y]
      rw [mul_mul_mul_comm,← pow_add,← pow_add,ha,hb]

#print axioms exceptionNeroCubicSplit
end Q484.Crystal
