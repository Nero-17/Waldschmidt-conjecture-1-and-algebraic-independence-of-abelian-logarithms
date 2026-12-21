import JYShiftHeight
import JZShiftEntries

namespace Q484.Main
open Finset
variable {K W I : Type} [Field K] [Fintype W] [Fintype I] [DecidableEq I]

theorem shift_det_local (ab : K →*₀ ℝ)
    (pos : ∀ x, 0 ≤ ab x) (neg : ∀ x, ab (-x) = ab x)
    (arch : Bool) (tri : ∀ x y, ab (x + y) ≤
      if arch then ab x + ab y else max (ab x) (ab y))
    (M : Matrix I I K) (B : ℝ) (hb : 1 ≤ B) (hm : ∀ i j, ab (M i j) ≤ B) :
    ab M.det ≤ (if arch then (Fintype.card (Equiv.Perm I) : ℝ) else 1) *
      B ^ Fintype.card I := by
  classical
  have term (σ : Equiv.Perm I) :
      ab (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ B ^ Fintype.card I := by
    have sg (u : ℤˣ) (x : K) : ab (u • x) = ab x := by
      rcases Int.units_eq_one_or u with h | h
      · simp [h]
      · simp [h, Units.smul_def, neg]
    rw [sg, map_prod]
    have hb₀ : 0 ≤ B := le_trans zero_le_one hb
    have bound (s : Finset I) : (∏ i ∈ s, ab (M (σ i) i)) ≤ B ^ s.card := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [prod_insert hi, card_insert_of_notMem hi, pow_succ', mul_comm B]
        exact (mul_le_mul_of_nonneg_left ih (pos _)).trans
          ((mul_le_mul_of_nonneg_right (hm (σ i) i) (pow_nonneg hb₀ _)).trans_eq
            (mul_comm _ _))
    simpa using bound univ
  have total (s : Finset (Equiv.Perm I)) :
      ab (∑ σ ∈ s, Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤
        (if arch then (s.card : ℝ) else 1) * B ^ Fintype.card I := by
    induction s using Finset.induction_on with
    | empty =>
      have hp := pow_nonneg (show 0 ≤ B by linarith) (Fintype.card I)
      cases arch <;> simp [hp]
    | @insert σ s hs ih =>
      rw [sum_insert hs, card_insert_of_notMem hs]
      refine (tri _ _).trans ?_
      cases arch
      · simp only [Bool.false_eq_true, if_false, one_mul] at ih ⊢
        exact max_le (term σ) ih
      · simp only [if_true, Nat.cast_add, Nat.cast_one] at ih ⊢
        rw [add_mul, one_mul, add_comm (_ * _) _]
        exact add_le_add (term σ) ih
  rw [Matrix.det_apply]
  simpa using total univ

theorem shift_det_height (ab : W → K →*₀ ℝ) (weight : W → ℝ)
    (hw : ∀ w, 0 ≤ weight w) (pos : ∀ w x, 0 ≤ ab w x)
    (neg : ∀ w x, ab w (-x) = ab w x) (arch : W → Bool)
    (tri : ∀ w x y, ab w (x + y) ≤
      if arch w then ab w x + ab w y else max (ab w x) (ab w y))
    (M : Matrix I I K) (C : ℝ)
    (hc : ∀ i j, (∑ w, weight w * max 0 (Real.log (ab w (M i j)))) ≤ C) :
    (∑ w, weight w * max 0 (Real.log (ab w M.det))) ≤
      (∑ w, weight w * Real.log (if arch w then (Fintype.card (Equiv.Perm I) : ℝ) else 1)) +
      (Fintype.card I : ℝ) * ((Fintype.card I : ℝ)^2 * C) := by
  obtain ⟨B, hb, hm, cost⟩ := shift_entry_envelope ab weight hw M C hc
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left cost (by positivity)))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  let D : ℝ := if arch w then (Fintype.card (Equiv.Perm I) : ℝ) else 1
  have hd : 1 ≤ D := by
    unfold D
    split
    · exact_mod_cast (show 1 ≤ Fintype.card (Equiv.Perm I) from Fintype.card_pos)
    · exact le_rfl
  have hp : 0 < D := by linarith
  have hbp : 0 < B w := lt_of_lt_of_le zero_lt_one (hb w)
  have bound : max 0 (Real.log (ab w M.det)) ≤
      Real.log D + (Fintype.card I : ℝ) * Real.log (B w) := by
    rw [← Real.log_pow, ← Real.log_mul hp.ne' (pow_ne_zero _ hbp.ne')]
    have h := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hd
      (one_le_pow₀ (hb w) (n := Fintype.card I)))
    refine max_le h ?_
    rcases (pos w M.det).eq_or_lt with hz | hz
    · rw [← hz, Real.log_zero]
      exact h
    exact Real.log_le_log hz (shift_det_local (ab w) (pos w) (neg w) (arch w)
      (tri w) M (B w) (hb w) (hm w))
  refine (mul_le_mul_of_nonneg_left bound (hw w)).trans_eq ?_
  dsimp [D]
  ring

theorem shift_det_inverse_product {Row : Type} (L g : ℕ) (s : Fin L → Row)
    (M : (Fin L → Row) → Finset (Fin L) → Matrix I I K)
    (ab : W → K →*₀ ℝ) (weight : W → ℝ)
    (hw : ∀ w, 0 ≤ weight w) (pos : ∀ w x, 0 ≤ ab w x)
    (neg : ∀ w x, ab w (-x) = ab w x) (arch : W → Bool)
    (tri : ∀ w x y, ab w (x + y) ≤
      if arch w then ab w x + ab w y else max (ab w x) (ab w y))
    (C : ℝ) (hC : 0 ≤ C)
    (hn : ∀ t ∈ (univ : Finset (Fin L)).powersetCard (g+1), (M s t).det ≠ 0)
    (pf : ∀ t ∈ (univ : Finset (Fin L)).powersetCard (g+1),
      ∑ w, weight w * Real.log (ab w (M s t).det) = 0)
    (hc : ∀ t ∈ (univ : Finset (Fin L)).powersetCard (g+1),
      ∀ i j, (∑ w, weight w * max 0 (Real.log (ab w (M s t i j)))) ≤ C) :
    (∑ w, weight w * max 0 (Real.log (ab w
      (∏ t : ↥((univ : Finset (Fin L)).powersetCard (g+1)), (M s t.val).det⁻¹)))) ≤
      (L : ℝ) ^ (g+1) * ((∑ w, weight w * Real.log
        (if arch w then (Fintype.card (Equiv.Perm I) : ℝ) else 1)) +
        (Fintype.card I : ℝ) * ((Fintype.card I : ℝ)^2 * C)) := by
  have hcost := shift_inverse_den_height L g (fun r t => (M r t).det) s hn ab weight hw
    _ (by
      apply add_nonneg _ (by positivity)
      refine Finset.sum_nonneg fun w _ => mul_nonneg (hw w) (Real.log_nonneg ?_)
      split
      · exact_mod_cast (show 1 ≤ Fintype.card (Equiv.Perm I) from Fintype.card_pos)
      · exact le_rfl) pf
    (fun t ht => shift_det_height ab weight hw pos neg arch tri (M s t) C (hc t ht))
  exact hcost.1.trans hcost.2

end Q484.Main
