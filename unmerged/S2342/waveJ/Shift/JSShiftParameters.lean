import JSShiftScale
import JSShiftRisk
import JLShiftSparse
open Filter
namespace Q484.Main
theorem shift_parameters (n C H g : ℕ) (hg : 0 < g) (a b ε J : ℝ)
    (he : 0 < ε) (hj : 0 ≤ J) (L : ℕ → ℕ)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, (L N : ℝ) ≤ (N:ℝ)^δ) :
    ∃ c : ℕ, a+1 < 1*(c:ℝ) ∧ b+1 < ε/2*(c:ℝ) ∧
      ∀ᶠ N : ℕ in atTop, (3:ℝ) ≤ N ∧
      (((n+1 : ℕ) : ℝ) * C * (L N : ℝ)^(g+1) + (L N : ℝ)^2) * 3 < (N:ℝ)^2 ∧
      (L N:ℝ)*H ≤ (N:ℝ) ∧ (L N:ℝ)*J ≤ (N:ℝ)^(ε/2) := by
  obtain ⟨c, hf, hi⟩ := shift_exponent_common a b ε he
  refine ⟨c, hf, hi, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    Q484.Shift.sparse_collision_room g hg (((n+1:ℕ):ℝ)*C) (fun N => (L N : ℝ))
      (fun N => Nat.cast_nonneg _) hsmall,
    shift_absorb (fun N => (L N:ℝ)) H (Nat.cast_nonneg _) hsmall 1 zero_lt_one,
    shift_absorb (fun N => (L N:ℝ)) J hj hsmall (ε/2) (half_pos he)] with N hn h hf' hi'
  exact ⟨by exact_mod_cast hn, h, by simpa using hf', hi'⟩
end Q484.Main
#print axioms Q484.Main.shift_parameters
