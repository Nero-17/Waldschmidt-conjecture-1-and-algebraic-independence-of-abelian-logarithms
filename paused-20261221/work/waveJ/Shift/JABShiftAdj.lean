import JZShiftDet
namespace Q484.Main
open Finset
variable {K W I : Type} [Field K] [Fintype W] [Fintype I] [DecidableEq I]
    (ab : W → K →*₀ ℝ) (weight : W → ℝ)
    (hw : ∀ w, 0 ≤ weight w) (pos : ∀ w x, 0 ≤ ab w x)
    (neg : ∀ w x, ab w (-x) = ab w x) (arch : W → Bool)
    (tri : ∀ w x y, ab w (x + y) ≤
      if arch w then ab w x + ab w y else max (ab w x) (ab w y))

include hw pos neg tri in
theorem shift_adj_entry (M : Matrix I I K) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ i j, (∑ w, weight w * max 0 (Real.log (ab w (M i j)))) ≤ C)
    (i j : I) :
    (∑ w, weight w * max 0 (Real.log (ab w (M.adjugate i j)))) ≤
      (∑ w, weight w * Real.log (if arch w then (Fintype.card (Equiv.Perm I) : ℝ) else 1)) +
      (Fintype.card I : ℝ) * ((Fintype.card I : ℝ)^2 * C) := by
  rw [Matrix.adjugate_apply]
  refine shift_det_height ab weight hw pos neg arch tri _ C ?_
  intro r q
  have row : (M.updateRow j (Pi.single i 1)) r q =
      (Function.update (fun k : I => fun l : I => M k l) j (Pi.single i 1) r) q := rfl
  simp only [row]
  by_cases hr : r = j
  · subst r
    by_cases hq : q = i
    · subst q
      simpa [Pi.single_apply] using hC
    · simpa [Pi.single_apply, hq, Ne.symm hq] using hC
  · simpa [Function.update_of_ne hr] using hc r q

include hw pos neg tri in
theorem shift_adj_cost [Nonempty I] (M : Matrix I I K) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ i j, (∑ w, weight w * max 0 (Real.log (ab w (M i j)))) ≤ C) :
    ∃ cost : W → ℝ, (∀ w, 0 ≤ cost w) ∧
      (∀ w i j, max 0 (Real.log (ab w (M.adjugate i j))) +
        Real.log (if arch w then (Fintype.card I : ℝ) else 1) ≤ cost w) ∧
      (∑ w, weight w * cost w) ≤ (Fintype.card I : ℝ)^2 *
        ((∑ w, weight w * Real.log (if arch w then (Fintype.card (Equiv.Perm I) : ℝ) else 1)) +
        (Fintype.card I : ℝ) * ((Fintype.card I : ℝ)^2 * C)) +
        ∑ w, weight w * Real.log (if arch w then (Fintype.card I : ℝ) else 1) := by
  obtain ⟨B, hb, hm, hcost⟩ := shift_entry_envelope ab weight hw M.adjugate _
    (shift_adj_entry ab weight hw pos neg arch tri M C hC hc)
  refine ⟨fun w => Real.log (B w) + Real.log (if arch w then (Fintype.card I : ℝ) else 1),
    ?_, ?_, ?_⟩
  · intro w
    refine add_nonneg (Real.log_nonneg (hb w)) (Real.log_nonneg ?_)
    split
    · exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
    · exact le_rfl
  · intro w i j
    refine add_le_add ?_ le_rfl
    refine max_le (Real.log_nonneg (hb w)) ?_
    rcases (pos w (M.adjugate i j)).eq_or_lt with hz | hz
    · rw [← hz, Real.log_zero]
      exact Real.log_nonneg (hb w)
    exact Real.log_le_log hz (hm w i j)
  · simp only [mul_add, Finset.sum_add_distrib] at hcost ⊢
    exact add_le_add hcost le_rfl
end Q484.Main
