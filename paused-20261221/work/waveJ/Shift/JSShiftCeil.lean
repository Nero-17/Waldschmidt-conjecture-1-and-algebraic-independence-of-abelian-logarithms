import JSShiftScale
import JSShiftParameters

open Filter
namespace Q484.Main

theorem shift_ceil_subpower (A : ℝ) (hA : 40 < A) (R : ℕ → ℝ)
    (hr : ∀ᶠ n : ℕ in atTop, 1 ≤ R n)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, R n ≤ (n:ℝ)^δ) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (⌈R n ^ (2*A+5)⌉₊ : ℝ) ≤ (n:ℝ)^δ := by
  have hp : 0 < 2*A+5 := by linarith
  have powered : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      R n ^ (2*A+5) ≤ (n:ℝ)^δ := by
    intro δ hd
    filter_upwards [hr, hsmall _ (div_pos hd hp)] with n h hn
    refine (Real.rpow_le_rpow (zero_le_one.trans h) hn hp.le).trans_eq ?_
    rw [← Real.rpow_mul (Nat.cast_nonneg _), div_mul_cancel₀ _ hp.ne']
  intro δ hd
  filter_upwards [hr, shift_absorb _ 2 (by norm_num) powered δ hd] with n h hb
  exact (shift_ceil_le_twice (R n) A h (by linarith)).trans
    ((mul_comm _ _).trans_le hb)

theorem shift_paper_parameters (n C H g : ℕ) (hg : 0 < g) (a b ε J A : ℝ)
    (he : 0 < ε) (hj : 0 ≤ J) (hA : 40 < A) (R : ℕ → ℝ)
    (hr : ∀ᶠ N : ℕ in atTop, 1 ≤ R N)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, R N ≤ (N:ℝ)^δ) :
    let L := fun N => ⌈R N ^ (2*A+5)⌉₊
    ∃ c : ℕ, a+1 < 1*(c:ℝ) ∧ b+1 < ε/2*(c:ℝ) ∧
      ∀ᶠ N : ℕ in atTop, (3:ℝ) ≤ N ∧
      (((n+1 : ℕ) : ℝ) * C * (L N : ℝ)^(g+1) + (L N : ℝ)^2) * 3 < (N:ℝ)^2 ∧
      (L N:ℝ)*H ≤ (N:ℝ) ∧ (L N:ℝ)*J ≤ (N:ℝ)^(ε/2) := by
  intro L
  exact shift_parameters n C H g hg a b ε J he hj L (shift_ceil_subpower A hA R hr hsmall)
end Q484.Main
#print axioms Q484.Main.shift_paper_parameters
