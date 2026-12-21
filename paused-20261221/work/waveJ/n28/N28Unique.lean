import Mathlib

namespace Q484.N28

variable {K : Type*} [Field K] [CharZero K]

/-- Taylor coefficients at a regular centre a. The second sequence represents
Dy. The two rows are the coefficients of 2λ(λ−1)y' = Dy and 2(Dy)' = −y.
At degree zero the factor n kills the truncated predecessor. -/
def LegendreTaylor (a : K) (y dy : ℕ → K) : Prop :=
  ∀ n : ℕ,
    2 * a * (a - 1) * ((n : K) + 1) * y (n + 1) +
      2 * (2 * a - 1) * n * y n +
      2 * ((n - 1 : ℕ) : K) * y (n - 1) = dy n ∧
    2 * ((n : K) + 1) * dy (n + 1) = -y n

theorem legendreTaylor_unique {a : K} (ha : a ≠ 0) (hb : a ≠ 1)
    {y dy z dz : ℕ → K} (hy : LegendreTaylor a y dy)
    (hz : LegendreTaylor a z dz) (h0 : y 0 = z 0) (h1 : dy 0 = dz 0) :
    y = z ∧ dy = dz := by
  have he : ∀ n, y n = z n ∧ dy n = dz n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => exact ⟨h0, h1⟩
      | succ n =>
        obtain ⟨hyn, hdn⟩ := ih n (Nat.lt_succ_self n)
        have hp := (ih (n - 1) (by omega)).1
        have hn : (n : K) + 1 ≠ 0 := by
          exact_mod_cast Nat.succ_ne_zero n
        obtain ⟨hleft, hright⟩ := hy n
        rw [hyn, hp, hdn] at hleft
        rw [hyn] at hright
        constructor
        · apply mul_left_cancel₀ (mul_ne_zero
            (mul_ne_zero (mul_ne_zero two_ne_zero ha) (sub_ne_zero.mpr hb)) hn)
          exact add_right_cancel (add_right_cancel (hleft.trans (hz n).1.symm))
        · apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hn)
          exact hright.trans (hz n).2.symm
  exact ⟨funext fun n => (he n).1, funext fun n => (he n).2⟩

/-- Identify both columns before applying the same evaluation at a nearby point. -/
theorem legendreTaylor_eval_eq {a e : K} (ha : a ≠ 0) (hb : a ≠ 1)
    {f df g dg u du v dv : ℕ → K}
    (hf : LegendreTaylor a f df) (hg : LegendreTaylor a g dg)
    (hu : LegendreTaylor a u du) (hv : LegendreTaylor a v dv)
    (hf0 : f 0 = 1) (hdf0 : df 0 = e) (hg0 : g 0 = 0) (hdg0 : dg 0 = 1)
    (hu0 : u 0 = 1) (hdu0 : du 0 = e) (hv0 : v 0 = 0) (hdv0 : dv 0 = 1)
    (eval : (ℕ → K) → K) :
    (eval f, eval g, eval df, eval dg) = (eval u, eval v, eval du, eval dv) := by
  obtain ⟨hfu, hdu⟩ := legendreTaylor_unique ha hb hf hu
    (hf0.trans hu0.symm) (hdf0.trans hdu0.symm)
  obtain ⟨hgv, hdv⟩ := legendreTaylor_unique ha hb hg hv
    (hg0.trans hv0.symm) (hdg0.trans hdv0.symm)
  rw [hfu, hdu, hgv, hdv]

end Q484.N28
