import Q484.Quant.Reduction
namespace Q484.Native1421
open Q484.Quant

private theorem chooseShiftMono (a : ℕ) {k l : ℕ} (h : k ≤ l) :
    Nat.choose (a + k) k ≤ Nat.choose (a + l) l := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    rw [Nat.add_succ, Nat.choose_succ_succ]
    omega

theorem fourth16Threshold {n d d₀ r : ℕ} {E : ℝ}
    (hn : 0 < n) (hd : 0 < d) (hle : d ≤ d₀) (hr : 2 ≤ r)
    (he : criticalExponent n (d₀ * r) < E) :
    criticalExponent n (d * r) < E := by
  have hk : 1 ≤ n * (d * r) := Nat.mul_pos hn (Nat.mul_pos hd (by omega))
  have hkk := Nat.mul_le_mul_left n (Nat.mul_le_mul_right r hle)
  have hs : stoppingDimension n (d*r) - 1 ≤ stoppingDimension n (d₀*r) - 1 := by
    unfold stoppingDimension
    rw [show 1+n+n^2+n*(d*r)-1 = n+n^2+n*(d*r) by omega,
        show 1+n+n^2+n*(d₀*r)-1 = n+n^2+n*(d₀*r) by omega]
    exact Nat.sub_le_sub_right (chooseShiftMono (n+n^2) hkk) 1
  have hp := (Nat.pow_le_pow_left hkk (stoppingDimension n (d*r)-1)).trans
    (Nat.pow_le_pow_right (hk.trans hkk) hs)
  apply lt_of_le_of_lt _ he
  unfold criticalExponent
  exact_mod_cast Nat.mul_le_mul hp (Nat.factorial_le hs)

theorem fourth15MixedThreshold {g t r : ℕ} {E : ℝ}
    (hgt : 0 < g ∨ 0 < t) (hr : 2 ≤ r)
    (he : criticalExponent (2*g+t) r < E) :
    0 < stoppingDimension (2*g+t) r ∧ 1 < E := by
  have hn : 0 < 2*g+t := by omega
  have hk : 1 ≤ (2*g+t)*r := Nat.mul_pos hn (by omega)
  refine ⟨Nat.choose_pos (by omega), lt_of_le_of_lt ?_ he⟩
  unfold criticalExponent
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hk))
    (by exact_mod_cast (Nat.factorial_pos (stoppingDimension (2*g+t) r - 1) :
      1 ≤ (stoppingDimension (2*g+t) r - 1).factorial))
end Q484.Native1421
