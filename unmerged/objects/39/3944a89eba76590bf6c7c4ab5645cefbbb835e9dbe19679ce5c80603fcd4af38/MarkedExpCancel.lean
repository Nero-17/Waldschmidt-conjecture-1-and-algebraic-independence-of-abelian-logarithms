import Q484.MixedFull.MarkedExpJet
namespace Q484.Mixed
open scoped Classical
variable {F : Type} [Field F] [CharZero F]

private theorem markedTaylorAdd (x y : F) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      x ^ k / (k.factorial : F) * (y ^ (n-k) / ((n-k).factorial : F))) =
      (x + y) ^ n / (n.factorial : F) := by
  rw [add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hfac : (n.factorial : F) =
      (n.choose k : F) * (k.factorial : F) * ((n-k).factorial : F) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkn).symm
  have hk0 : (k.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd0 : ((n-k).factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn0 : (n.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hk0 hd0) hn0, hfac]
  ring

private theorem markedJetAddition {d : ℕ} (z w : Fin d → F) (a : Fin d → ℕ) :
    (∑ b ∈ Finset.Iic a,
      (∏ j, z j ^ (a j - b j) / ((a j - b j).factorial : F)) *
      (∏ j, w j ^ b j / ((b j).factorial : F))) =
    ∏ j, (z j + w j) ^ a j / ((a j).factorial : F) := by
  have box : Finset.Iic a = Fintype.piFinset (fun j => Finset.range (a j + 1)) := by
    ext b
    rw [Finset.mem_Iic, Fintype.mem_piFinset]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
    rfl
  have one (j : Fin d) :
      (z j + w j) ^ a j / ((a j).factorial : F) =
        ∑ n ∈ Finset.range (a j + 1),
          z j ^ (a j - n) / ((a j - n).factorial : F) *
            (w j ^ n / (n.factorial : F)) := by
    rw [add_comm (z j), ← markedTaylorAdd]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [box]
  simp only [one]
  rw [Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun _ _ => (Finset.prod_mul_distrib).symm

theorem markedExpJet_eq {d : ℕ} (t : Fin d) (a : F) (k : Fin d → ℕ) :
    markedExpJet t a k = ∏ i, ((if i = t then a else 0) ^ k i / ((k i).factorial : F)) := by
  unfold markedExpJet
  split
  next h =>
    rw [Finset.prod_eq_single t]
    · simp
    · intro i _ hi
      simp [h i hi]
    · simp
  next h =>
    push Not at h
    obtain ⟨i,hi,hk⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi,zero_pow hk])).symm

theorem markedExpCancel {d : ℕ} (t : Fin d) (a : F) (w : Fin d → F) :
    jetConvolution (markedExpJet t a)
      (fun k => ∏ i, ((w i - (if i = t then a else 0)) ^ k i / ((k i).factorial : F))) =
      fun k => ∏ i, (w i ^ k i / ((k i).factorial : F)) := by
  funext k
  simp only [jetConvolution, markedExpJet_eq, Pi.sub_apply]
  simpa only [show ∀ x y : F, x + (y - x) = y by intros; abel] using markedJetAddition
    (fun i => if i = t then a else 0) (fun i => w i - (if i = t then a else 0)) k

#print axioms markedExpCancel
end Q484.Mixed
