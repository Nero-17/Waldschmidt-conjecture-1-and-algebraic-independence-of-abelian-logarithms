import Mathlib

namespace Q484.Quant

theorem n15Stop {u : ℕ} (w : ℕ → ℕ) (initial : w 0 ≤ u)
    (positive : ∀ j ≤ u, 0 < w j) (decrease : ∀ j < u, w (j+1) ≤ w j)
    (k ε a : ℝ) (hk : 0 < k) (he : 0 < ε) (ha : 0 < a) :
    ∃ j < u, w (j+1) = w j ∧ w j ≤ u - j ∧
      (∀ i < j, w (i+1) < w i) ∧
      ∃ β lam : ℝ, 1 / ((2*k+ε) * ((u-j : ℕ) : ℝ)) < β ∧
        β < 1 / (2*k*(w j : ℝ)) ∧ 2*a*k*(w j : ℝ) < lam ∧ lam < a / β := by
  classical
  have drop (j : ℕ) (hj : j ≤ u) (h : ∀ i < j, w (i+1) ≠ w i) : w j + j ≤ u := by
    induction j with
    | zero => simpa using initial
    | succ j ih =>
      have prev := ih (by omega) (fun i hi => h i (by omega))
      have hlt := lt_of_le_of_ne (decrease j (by omega)) (h j (by omega))
      omega
  have hex : ∃ j, j < u ∧ w (j+1) = w j := by
    by_contra hn
    have hu := drop u le_rfl (fun i hi eq => hn ⟨i,hi,eq⟩)
    have hp := positive u le_rfl
    omega
  let j := Nat.find hex
  obtain ⟨hj,heq⟩ := Nat.find_spec hex
  change j < u at hj
  have prior (i : ℕ) (hi : i < j) : w (i+1) ≠ w i :=
    fun eq => Nat.find_min hex hi ⟨hi.trans hj,eq⟩
  have hw : w j ≤ u - j := by have := drop j hj.le prior; omega
  refine ⟨j,hj,heq,hw,fun i hi => lt_of_le_of_ne (decrease i (hi.trans hj)) (prior i hi),?_⟩
  have hp : 0 < (w j : ℝ) := by exact_mod_cast positive j hj.le
  have hr : (w j : ℝ) ≤ ((u-j : ℕ) : ℝ) := by exact_mod_cast hw
  have hden : 2*k*(w j : ℝ) < (2*k+ε)*((u-j : ℕ) : ℝ) :=
    (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ he) hp).trans_le
      (mul_le_mul_of_nonneg_left hr (by positivity))
  obtain ⟨β,hβ,hβ'⟩ := exists_between (one_div_lt_one_div_of_lt (by positivity) hden)
  have hβp : 0 < β := lt_trans (one_div_pos.mpr ((show 0 < 2*k*(w j : ℝ) by positivity).trans hden)) hβ
  have hlam : 2*a*k*(w j : ℝ) < a / β := by
    apply (lt_div_iff₀ hβp).mpr
    have hb := (lt_div_iff₀ (by positivity : 0 < 2*k*(w j : ℝ))).mp hβ'
    calc
      _ = a * (β * (2*k*(w j : ℝ))) := by ring
      _ < a * 1 := mul_lt_mul_of_pos_left hb ha
      _ = a := mul_one _
  obtain ⟨lam',hl,hr'⟩ := exists_between hlam
  exact ⟨β,lam',hβ,hβ',hl,hr'⟩
end Q484.Quant
