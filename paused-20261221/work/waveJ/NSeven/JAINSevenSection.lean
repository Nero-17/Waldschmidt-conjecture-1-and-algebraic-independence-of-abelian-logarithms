import JAHNSevenOutputs

namespace Q484.AddGauss
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [IsUltrametricDist V]

theorem n7_section_multiple_bound (u : G → V) (hzero : u 0 = 0)
    (B : ℝ) (hB : 0 ≤ B)
    (herr : ∀ x y, ‖u (x + y) - (u x + u y)‖ ≤ B)
    (T : G) (N : ℕ) (hT : N • T = 0) :
    ‖N • u T‖ ≤ B := by
  have h (n : ℕ) : ‖u (n • T) - n • u T‖ ≤ B := by
    induction n with
    | zero => simpa [hzero] using hB
    | succ n ih =>
      rw [succ_nsmul, succ_nsmul]
      rw [show u (n • T + T) - (n • u T + u T) =
          (u (n • T + T) - (u (n • T) + u T)) + (u (n • T) - n • u T) by abel]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (herr _ _) ih)
  simpa only [hT, hzero, zero_sub, norm_neg] using h N

theorem n7_section_prime_to_p_bound {L : Type*}
    [NontriviallyNormedField L] [IsUltrametricDist L] [NormedSpace L V]
    (u : G → V) (hzero : u 0 = 0) (B : ℝ) (hB : 0 ≤ B)
    (herr : ∀ x y, ‖u (x + y) - (u x + u y)‖ ≤ B)
    (p : ℕ) (prime : p.Prime) (hp : ‖(p : L)‖ < 1)
    (T : G) (N : ℕ) (hT : N • T = 0) (hN : ¬ p ∣ N) :
    ‖u T‖ ≤ B := by
  have h := n7_section_multiple_bound u hzero B hB herr T N hT
  rw [← Nat.cast_smul_eq_nsmul L N (u T), norm_smul, jahNSeven_unit p N prime hp hN, one_mul] at h
  exact h

end Q484.AddGauss
