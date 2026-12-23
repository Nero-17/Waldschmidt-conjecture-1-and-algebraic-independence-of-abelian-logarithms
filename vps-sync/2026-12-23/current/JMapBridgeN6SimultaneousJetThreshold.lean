import Mathlib

namespace Q484.PackSeven
open Filter Asymptotics

private theorem n6NatLittleOThreshold {X M : ℕ → ℕ}
    (small : (fun j => (X j : ℝ)) =o[atTop] (fun j => (M j : ℝ)))
    (a : ℕ) (ha : 0 < a) :
    ∀ᶠ j in atTop, a * X j ≤ M j := by
  have pos : (0 : ℝ) < a := by exact_mod_cast ha
  filter_upwards [small.def (show (0 : ℝ) < 1 / (a : ℝ) from one_div_pos.mpr pos)] with j hj
  change ‖(X j : ℝ)‖ ≤ 1 / (a : ℝ) * ‖(M j : ℝ)‖ at hj
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    div_mul_eq_mul_div, one_mul, le_div_iff₀ pos, mul_comm] at hj
  exact_mod_cast hj

/- N6Jet, TeX 868. Intersect this eventual event with n6PaperRoundedJetOperator
at its original M = ⌈m * smoothR(m)^(d+1)⌉₊. Use the third inequality for the
jetIndices budget at B = M/2 and the first two for H,L in the same operator.
The parent supplies growth of this M and the separate little-o proofs for its
actual H,L,T,h*J,J, along with the chart and Taylor inputs. -/
theorem n6SimultaneousJetThreshold (M H L T h J : ℕ → ℕ) (n : ℕ) (hn : 0 < n)
    (grow : Tendsto M atTop atTop)
    (smallH : (fun j => (H j : ℝ)) =o[atTop] (fun j => (M j : ℝ)))
    (smallL : (fun j => (L j : ℝ)) =o[atTop] (fun j => (M j : ℝ)))
    (smallT : (fun j => (T j : ℝ)) =o[atTop] (fun j => (M j : ℝ)))
    (smallProd : (fun j => (h j : ℝ) * (J j : ℝ)) =o[atTop] (fun j => (M j : ℝ)))
    (smallJ : (fun j => (J j : ℝ)) =o[atTop] (fun j => (M j : ℝ))) :
    ∀ᶠ j in atTop, 8 * H j ≤ M j ∧ 2 * (L j + H j) ≤ M j ∧
      T j + n * Nat.clog 2 (J j + n) + h j * J j + 2 ≤ M j / 2 := by
  have prod : (fun j => ((h j * J j : ℕ) : ℝ)) =o[atTop] (fun j => (M j : ℝ)) := by
    simpa only [Nat.cast_mul] using smallProd
  filter_upwards [n6NatLittleOThreshold smallH 8 (by decide),
    n6NatLittleOThreshold smallL 8 (by decide),
    n6NatLittleOThreshold smallT 8 (by decide),
    n6NatLittleOThreshold (X := fun j => h j * J j) prod 8 (by decide),
    n6NatLittleOThreshold smallJ (8*n) (Nat.mul_pos (by decide) hn),
    grow.eventually (eventually_ge_atTop (8 * (n*n + 2)))] with j hH hL hT hp hJ hM
  change 8 * (h j * J j) ≤ M j at hp
  change 8 * (n*n + 2) ≤ M j at hM
  rw [Nat.mul_assoc] at hJ
  have clog : Nat.clog 2 (J j + n) ≤ J j + n := by
    apply Nat.clog_le_of_le_pow
    exact (Nat.lt_pow_self (by decide : 1 < (2 : ℕ))).le
  have term := Nat.mul_le_mul_left n clog
  rw [Nat.mul_add] at term
  exact ⟨hH,by omega,by omega⟩

#print axioms n6SimultaneousJetThreshold
end Q484.PackSeven
