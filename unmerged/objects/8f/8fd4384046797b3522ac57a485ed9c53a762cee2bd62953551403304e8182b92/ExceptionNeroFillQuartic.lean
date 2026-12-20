import Q484.Crystal.ExceptionFourPolar

namespace Q484.Crystal
variable {K : Type} [Field K]
    (p q : Fin 4 → K × K) (r s : Fin 4 → Fin 5 → K)
    (hr : ∀ (d : Fin 4) (u : Fin 2 → K), fourPolarRead p q (r d) (fun _ => u) =
      u 0 ^ d.val * u 1 ^ (3-d.val) * u 0)
    (hs : ∀ (d : Fin 4) (u : Fin 2 → K), fourPolarRead p q (s d) (fun _ => u) =
      u 0 ^ d.val * u 1 ^ (3-d.val) * u 1)

include hr hs in
theorem exceptionNeroFillQuartic {a b : ℕ} (h : a+b=4) :
    ∃ c : Fin 5 → K, (c ∈ Set.range r ∨ c ∈ Set.range s) ∧
      ∀ u : Fin 2 → K, fourPolarRead p q c (fun _ => u) = u 0 ^ a * u 1 ^ b := by
  by_cases ha : a = 0
  · have hb : b = 4 := by omega
    refine ⟨s 0, Or.inr ⟨0,rfl⟩, fun u => ?_⟩
    rw [hs, ha, hb]
    simp only [Fin.val_zero, Nat.sub_zero, pow_zero, one_mul]
    ring
  · let d : Fin 4 := ⟨a-1, by omega⟩
    have hd : d.val = a-1 := rfl
    have hb : 3-d.val = b := by omega
    refine ⟨r d, Or.inl ⟨d,rfl⟩, fun u => ?_⟩
    rw [hr, hb, mul_right_comm, ← pow_succ, show d.val+1=a by omega]

include hr hs in
theorem exceptionNeroFillQuarticProduct {a b k e : ℕ} (h : a+b=4*k+e) :
    ∃ (c : Fin k → Fin 5 → K) (x y : ℕ), x+y=e ∧
      (∀ l, c l ∈ Set.range r ∨ c l ∈ Set.range s) ∧
      ∀ u : Fin 2 → K, (∏ l, fourPolarRead p q (c l) (fun _ => u)) *
        (u 0 ^ x * u 1 ^ y) = u 0 ^ a * u 1 ^ b := by
  induction k generalizing a b with
  | zero =>
    refine ⟨Fin.elim0,a,b,by omega,fun l => Fin.elim0 l,fun u => ?_⟩
    simp
  | succ k ih =>
    let i := min a 4
    have hi : i ≤ a := min_le_left _ _
    have hj : 4-i ≤ b := by unfold i; omega
    obtain ⟨v,hv,ev⟩ := exceptionNeroFillQuartic p q r s hr hs
      (a := i) (b := 4-i) (by unfold i; omega)
    obtain ⟨c,x,y,hxy,hc,ec⟩ := ih (a := a-i) (b := b-(4-i)) (by unfold i; omega)
    refine ⟨Fin.cons v c,x,y,hxy,?_,?_⟩
    · intro l
      refine Fin.cases ?_ (fun j => ?_) l
      · simpa only [Fin.cons_zero] using hv
      · simpa only [Fin.cons_succ] using hc j
    · intro u
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ev]
      rw [mul_assoc, ec, mul_mul_mul_comm, ← pow_add, ← pow_add,
        Nat.add_sub_of_le hi, Nat.add_sub_of_le hj]

include hr hs in
theorem exceptionNeroFillQuarticSpan {a b : ℕ} (h : a+b=4) :
    (fun u : Fin 2 → K => u 0 ^ a * u 1 ^ b) ∈ Submodule.span K
      (Set.range fun i : Fin 5 => fun u : Fin 2 → K => fourPolarWord p q i (fun _ => u)) := by
  obtain ⟨c,_,hc⟩ := exceptionNeroFillQuartic p q r s hr hs h
  have eq : (fun u : Fin 2 → K => u 0 ^ a * u 1 ^ b) =
      ∑ i : Fin 5, c i • (fun u : Fin 2 → K => fourPolarWord p q i (fun _ => u)) := by
    funext u
    rw [← hc u]
    simp only [fourPolarRead, Finset.sum_apply, Pi.smul_apply]
  rw [eq]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

#print axioms exceptionNeroFillQuarticSpan
#print axioms exceptionNeroFillQuartic
#print axioms exceptionNeroFillQuarticProduct
end Q484.Crystal
