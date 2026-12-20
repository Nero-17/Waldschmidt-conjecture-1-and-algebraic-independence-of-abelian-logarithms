import Q484.Crystal.ExceptionNeroEvenRelation
namespace Q484.Crystal
open Q484.CrystalFull MvPolynomial

theorem neroEvenNonzero {k : Type} [Field k] [CharZero k] {s : ℕ}
    (p : MvPolynomial (Fin s × Fin 3) k) (hp : p ≠ 0) :
    ∃ B : Fin s → Frame k, (∀ i, (B i).det = 1) ∧ eval (neroEvenEntry B) p ≠ 0 := by
  let sq : ℕ → k := fun n => ((n+1 : ℕ) : k)^2
  have inj : Function.Injective sq := by
    intro n m h
    change ((n+1 : ℕ) : k)^2 = ((m+1 : ℕ) : k)^2 at h
    have hn : (n+1)^2 = (m+1)^2 := by exact_mod_cast h
    nlinarith
  let S : Fin s × Fin 3 → Set k := fun _ => Set.range sq
  by_contra! h
  apply hp
  apply MvPolynomial.funext_set S (fun _ => Set.infinite_range_of_injective inj)
  intro x hx
  have root (i : Fin s) : ∃ a : k, a ≠ 0 ∧ a*a = x (i,0) := by
    obtain ⟨n,hn⟩ := hx (i,0) (Set.mem_univ _)
    refine ⟨((n+1 : ℕ) : k), by exact_mod_cast Nat.succ_ne_zero n, ?_⟩
    rw [← pow_two]
    exact hn
  choose a ha eq using root
  let b := fun i => x (i,1) / a i
  let c := fun i => x (i,2) / a i
  let B : Fin s → Frame k := fun i => !![a i,b i;c i,(1+b i*c i)/a i]
  have hd (i : Fin s) : (B i).det = 1 := by
    simp [B, Matrix.det_fin_two, mul_div_cancel₀ _ (ha i)]
  have he : neroEvenEntry B = x := by
    funext ⟨i,j⟩
    fin_cases j
    · exact eq i
    · exact mul_div_cancel₀ _ (ha i)
    · exact mul_div_cancel₀ _ (ha i)
  rw [← he]
  exact h B hd

#print axioms neroEvenNonzero
end Q484.Crystal
