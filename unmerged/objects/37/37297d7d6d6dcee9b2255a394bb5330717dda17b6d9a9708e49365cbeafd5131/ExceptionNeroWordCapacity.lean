import Mathlib

namespace Q484.Crystal

theorem exceptionNeroWordSingle (d : ℕ) (hd : 8 ≤ d) :
    2 * (4*d+1)^5 ≤ (4*d).choose (2*d) := by
  induction d, hd using Nat.le_induction with
  | base =>
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 2*8 ≤ 4*8)]
    norm_num [Nat.factorial]
  | succ d hd ih =>
    have h₁ : 4 * (4*(d+1)+1) ≤ 5 * (4*d+1) := by omega
    have h₂ := Nat.pow_le_pow_left h₁ 5
    rw [mul_pow, mul_pow 5] at h₂
    have h₃ : (4*(d+1)+1)^5 ≤ 6 * (4*d+1)^5 := by omega
    rw [show 4*(d+1) = 4*d+4 by omega, show 2*(d+1) = 2*d+2 by omega,
      Nat.add_choose_eq]
    refine le_trans ?_ (Finset.single_le_sum (a := (2*d,2)) (f := fun ij : ℕ × ℕ =>
      (4*d).choose ij.1 * Nat.choose 4 ij.2) (fun _ _ => Nat.zero_le _) ?_)
    · change 2 * (4*d+4+1)^5 ≤ (4*d).choose (2*d) * 6
      rw [show 4*(d+1) = 4*d+4 by omega] at h₃
      omega
    · simp

theorem exceptionNeroWordCapacity {I : Type} [Fintype I] [Nonempty I]
    (d : I → ℕ) (hd : ∀ i, 8 ≤ d i) :
    2 * (∏ i, (4*d i+1)^5) ≤ ∏ i, (4*d i).choose (2*d i) := by
  have ht : 2 ≤ 2 ^ Fintype.card I := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (Fintype.card_pos (α := I)))
  calc
    _ ≤ 2 ^ Fintype.card I * (∏ i, (4*d i+1)^5) := Nat.mul_le_mul_right _ ht
    _ = ∏ i, 2 * (4*d i+1)^5 := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    _ ≤ _ := Finset.prod_le_prod fun i _ => exceptionNeroWordSingle (d i) (hd i)

theorem exceptionNeroWordSelect {J W : Type} [Fintype J] [DecidableEq W]
    (A : J → Finset W) (h : ∀ j, 2 * Fintype.card J ≤ (A j).card) :
    ∃ w : Fin 2 × J → W, Function.Injective w ∧ ∀ t, w t ∈ A t.2 := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun t : Fin 2 × J => A t.2)).mp
  intro s
  rcases s.eq_empty_or_nonempty with hs | ⟨t,ht⟩
  · simp [hs]
  have hc := Finset.card_le_univ s
  rw [Fintype.card_prod, Fintype.card_fin] at hc
  refine hc.trans ((h t.2).trans (Finset.card_le_card ?_))
  intro w hw
  exact Finset.mem_biUnion.mpr ⟨t,ht,hw⟩

#print axioms exceptionNeroWordSingle
#print axioms exceptionNeroWordCapacity
#print axioms exceptionNeroWordSelect
end Q484.Crystal
