import JResumeN28Center

namespace Q484.N28
variable {K : Type*} [NormedField K] [CharZero K]

theorem twoNormNat (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hp : ‖(2 : K)‖ < 1) :
    ∀ m : ℕ, m ≠ 0 → ‖(m : K)‖ = ‖(2 : K)‖ ^ multiplicity 2 m := by
  have hnat : ∀ n : ℕ, ‖(n : K)‖ ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (ultra _ _).trans (max_le ih (by simp))
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hd : 2 ∣ m
    · obtain ⟨k, hk⟩ := hd
      have hk0 : k ≠ 0 := by omega
      have hu := ih k (by omega) hk0
      have hmul : multiplicity 2 (2*k) = 1 + multiplicity 2 k := by
        have he (n : ℕ) : n.factorization 2 = multiplicity 2 n := by
          simp [Nat.factorization_def, Nat.prime_two]
        rw [← he, ← he, Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hk0]
        simp [Nat.prime_two.factorization]
      rw [hk, Nat.cast_mul, Nat.cast_ofNat, norm_mul, hu, hmul, pow_add, pow_one]
    · rw [Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr hd)), pow_zero]
      have hk : m = 2 * (m / 2) + 1 := by omega
      have hsmall : ‖(2 : K) * ((m / 2 : ℕ) : K)‖ < 1 := by
        rw [norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hnat _)) hp
      have heq : (m : K) + -((2 : K) * ((m / 2 : ℕ) : K)) = 1 := by
        have hc := congrArg (fun n : ℕ => (n : K)) hk
        push_cast at hc
        linear_combination hc
      have hu := ultra (m : K) (-((2 : K) * ((m / 2 : ℕ) : K)))
      rw [heq, norm_one, norm_neg] at hu
      exact le_antisymm (hnat m) ((le_max_iff.mp hu).resolve_right (not_le.mpr hsmall))

theorem initializedDiskAtTwo [CompleteSpace K]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (hp : ‖(2 : K)‖ < 1)
    (a e u r s t : K) (hint : ∀ i, ‖longCoeff u r s t a i‖ ≤ 1)
    (hunit : ‖longDisc u a‖ = 1) : InitializedDisk a e u r s t := by
  refine initializedDisk ultra (p := 2) ?_ a e u r s t hint hunit
  simpa using twoNormNat ultra hp

end Q484.N28
