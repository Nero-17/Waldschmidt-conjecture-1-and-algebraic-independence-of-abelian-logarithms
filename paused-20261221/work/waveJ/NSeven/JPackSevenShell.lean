import JPackSevenCut

namespace Q484.PackSeven

theorem parts_bound (f : ℕ → ℂ) (z : ℂ) (q : ℕ) (A B : ℝ)
    (hstep : ∀ k < q, f (k + 1) = z * f k)
    (htop : ‖f q‖ ≤ A * B ^ q) (hzero : ‖f 0‖ ≤ A) (hz : 0 < ‖z‖) :
    ‖f 0‖ ≤ A * min 1 ((B / ‖z‖) ^ q) := by
  have hiter : ∀ k ≤ q, f k = z ^ k * f 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [hstep k (by omega), ih (by omega), pow_succ]
      ring
  have hdecay : ‖f 0‖ ≤ A * (B / ‖z‖) ^ q := by
    rw [hiter q le_rfl, norm_mul, norm_pow] at htop
    rw [div_pow, ← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hz q)).mpr
    rwa [mul_comm]
  rcases le_total 1 ((B / ‖z‖) ^ q) with h | h
  · rw [min_eq_left h, mul_one]
    exact hzero
  · rw [min_eq_right h]
    exact hdecay

theorem integer_box {d M : ℕ} (S : Finset (Fin d → ℤ))
    (h : ∀ u ∈ S, ∀ i, -(M : ℤ) ≤ u i ∧ u i ≤ M) :
    S.card ≤ (2 * M + 1) ^ d := by
  let f : ↥S → Fin d → Fin (2 * M + 1) :=
    fun u i => ⟨(u.val i + (M : ℤ)).toNat, by
      have hi := h u.val u.property i
      omega⟩
  have hf : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    funext i
    have he := congrArg Fin.val (congrFun huv i)
    change (u.val i + (M : ℤ)).toNat = (v.val i + (M : ℤ)).toNat at he
    have hu := h u.val u.property i
    have hv := h v.val v.property i
    omega
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hf

theorem shell_count {d : ℕ} (S : Finset (Fin d → ℤ)) (h L : ℕ)
    (hb : ∀ u ∈ S, ∀ i, -((2^(h+1)*L : ℕ) : ℤ) ≤ u i ∧ u i ≤ ((2^(h+1)*L : ℕ) : ℤ)) :
    S.card ≤ (4 * L + 1) ^ d * (2 ^ d) ^ h := by
  have hone : 1 ≤ (2 : ℕ) ^ h := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  refine (integer_box (M := 2^(h+1)*L) S hb).trans ?_
  calc
    (2 * (2 ^ (h + 1) * L) + 1) ^ d
        ≤ ((4 * L + 1) * 2 ^ h) ^ d := by
          apply Nat.pow_le_pow_left
          rw [pow_succ]
          nlinarith only [hone]
    _ = (4 * L + 1) ^ d * (2 ^ d) ^ h := by
          rw [mul_pow, ← pow_mul, Nat.mul_comm h d, pow_mul]

theorem geometric_tail (f : ℕ → ℝ) (q : ℕ) (hf : ∀ n, 0 ≤ f n)
    (hb : ∀ n, f n ≤ (1 / 2 : ℝ) ^ (q + 1) * (1 / 2 : ℝ) ^ n) :
    Summable f ∧ (∑' n, f n) ≤ (1 / 2 : ℝ) ^ q := by
  have hg := (hasSum_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      ((1 / 2 : ℝ) ^ (q + 1))
  have hs := Summable.of_nonneg_of_le hf hb hg.summable
  refine ⟨hs, (hs.tsum_le_tsum hb hg.summable).trans ?_⟩
  rw [hg.tsum_eq, pow_succ]
  exact le_of_eq (by ring)

end Q484.PackSeven
