import JZCMDeriv

namespace Q484.JointCrystal

variable {K L : Type*} [NormedField K] [NormedField L]

theorem cmHpLog_map (σ : K →+* L) (x y b g : K) (h : ℕ) :
    σ (cmHpLog x y b g h) = cmHpLog (σ x) (σ y) (σ b) (σ g) h := by
  match h with
  | 0 => simp [cmHpLog]
  | 1 => simp [cmHpLog]
  | n + 2 => simp [cmHpLog, cmJet_map, map_div₀]

theorem cmHpLog_factorial [CharZero K] (x y b g : K) (n : ℕ) :
    cmHpLog x y b g (n + 2) * ((n + 2).factorial : K) =
      -cmJet x y b g n 1 0 0 := by
  have hn : ((n + 2).factorial : K) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n + 2)
  rw [cmHpLog, neg_mul, div_mul_cancel₀ _ hn]

theorem cmHpLog_map_factorial [CharZero L] (σ : K →+* L)
    (x y b g : K) (n : ℕ) :
    σ (cmHpLog x y b g (n + 2)) * ((n + 2).factorial : L) =
      -cmJet (σ x) (σ y) (σ b) (σ g) n 1 0 0 := by
  rw [cmHpLog_map, cmHpLog_factorial]

theorem cmHpLog_map_partialSum (σ : K →+* L) (x y b g q : K) (N : ℕ) :
    σ (∑ h ∈ Finset.range N, cmHpLog x y b g h * q ^ h) =
      ∑ h ∈ Finset.range N, cmHpLog (σ x) (σ y) (σ b) (σ g) h * (σ q) ^ h := by
  simp only [map_sum, map_mul, map_pow, cmHpLog_map]

end Q484.JointCrystal
