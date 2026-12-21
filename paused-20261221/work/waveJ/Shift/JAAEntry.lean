import JZShiftDet

namespace Q484.Main
open Finset
variable {K W U T I : Type} [Field K] [Fintype W] [Fintype U] [Fintype T]
    [Fintype I] [DecidableEq I]

theorem shift_vector_envelope (ab : W → K →*₀ ℝ) (wt : W → ℝ)
    (hw : ∀ w, 0 ≤ wt w) (x : U → K) (H : ℝ)
    (hx : ∀ i, (∑ w, wt w * max 0 (Real.log (ab w (x i)))) ≤ H) :
    ∃ B : W → ℝ, (∀ w, 1 ≤ B w) ∧ (∀ w i, ab w (x i) ≤ B w) ∧
      (∑ w, wt w * Real.log (B w)) ≤ (Fintype.card U : ℝ) * H := by
  let f := fun w i => max 0 (Real.log (ab w (x i)))
  have hp (w : W) (i : U) : 0 ≤ f w i := le_max_left _ _
  refine ⟨fun w => Real.exp (∑ i, f w i), ?_, ?_, ?_⟩
  · exact fun w => Real.one_le_exp_iff.mpr (sum_nonneg fun i _ => hp w i)
  · intro w i
    by_cases h : 0 < ab w (x i)
    · exact (Real.log_le_iff_le_exp h).mp ((le_max_right _ _).trans
        (single_le_sum (fun j _ => hp w j) (mem_univ i)))
    exact (le_of_not_gt h).trans (Real.exp_pos _).le
  · simp only [Real.log_exp, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact (sum_le_sum (s := univ) (fun i _ => hx i)).trans_eq (by simp)

theorem shift_poly_local (ab : K →*₀ ℝ) (pos : ∀ x, 0 ≤ ab x)
    (arch : Bool) (tri : ∀ x y, ab (x+y) ≤
      if arch then ab x + ab y else max (ab x) (ab y))
    (a : T → K) (x : U → K) (e : T → U → ℕ) (d : ℕ)
    (he : ∀ t, ∑ i, e t i ≤ d) (C B : ℝ) (hc : 1 ≤ C) (hb : 1 ≤ B)
    (ha : ∀ t, ab (a t) ≤ C) (hx : ∀ i, ab (x i) ≤ B) :
    ab (∑ t, a t * ∏ i, x i ^ e t i) ≤
      (if arch then (Fintype.card T : ℝ) + 1 else 1) * (C * B ^ d) := by
  classical
  have hc0 : 0 ≤ C := by linarith
  have hb0 : 0 ≤ B := by linarith
  have mono (t : T) : ab (a t * ∏ i, x i ^ e t i) ≤ C * B ^ d := by
    rw [map_mul, map_prod]
    refine mul_le_mul (ha t) ?_ (prod_nonneg fun i _ => pos _) hc0
    calc
      _ ≤ ∏ i, B ^ e t i := by
        have hp (s : Finset U) : (∏ i ∈ s, ab (x i ^ e t i)) ≤ ∏ i ∈ s, B ^ e t i := by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert i s hi ih =>
            rw [prod_insert hi, prod_insert hi, map_pow]
            exact mul_le_mul (pow_le_pow_left₀ (pos _) (hx i) _) ih
              (prod_nonneg fun k _ => pos _) (pow_nonneg hb0 _)
        exact hp univ
      _ = B ^ (∑ i, e t i) := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ B ^ d := pow_le_pow_right₀ hb (he t)
  have total (s : Finset T) : ab (∑ t ∈ s, a t * ∏ i, x i ^ e t i) ≤
      (if arch then (s.card : ℝ) + 1 else 1) * (C * B ^ d) := by
    induction s using Finset.induction_on with
    | empty =>
      have h := mul_nonneg hc0 (pow_nonneg hb0 d)
      simp [h]
    | @insert t s ht ih =>
      rw [sum_insert ht, card_insert_of_notMem ht]
      refine (tri _ _).trans ?_
      cases arch
      · simp only [Bool.false_eq_true, if_false, one_mul] at ih ⊢
        exact max_le (mono t) ih
      · simp only [if_true, Nat.cast_add, Nat.cast_one] at ih ⊢
        exact (add_le_add (mono t) ih).trans_eq (by ring)
  simpa using total univ

theorem shift_poly_height (ab : W → K →*₀ ℝ) (wt : W → ℝ)
    (hw : ∀ w, 0 ≤ wt w) (pos : ∀ w x, 0 ≤ ab w x)
    (arch : W → Bool) (tri : ∀ w x y, ab w (x+y) ≤
      if arch w then ab w x + ab w y else max (ab w x) (ab w y))
    (a : T → K) (x : U → K) (e : T → U → ℕ) (d : ℕ)
    (he : ∀ t, ∑ i, e t i ≤ d) (A H : ℝ)
    (ha : ∀ t, (∑ w, wt w * max 0 (Real.log (ab w (a t)))) ≤ A)
    (hx : ∀ i, (∑ w, wt w * max 0 (Real.log (ab w (x i)))) ≤ H) :
    (∑ w, wt w * max 0 (Real.log (ab w (∑ t, a t * ∏ i, x i ^ e t i)))) ≤
      (∑ w, wt w * Real.log (if arch w then (Fintype.card T : ℝ) + 1 else 1)) +
      ((Fintype.card T : ℝ) * A + (d : ℝ) * ((Fintype.card U : ℝ) * H)) := by
  obtain ⟨C,hc,hac,ca⟩ := shift_vector_envelope ab wt hw a A ha
  obtain ⟨B,hb,hxb,cb⟩ := shift_vector_envelope ab wt hw x H hx
  refine le_trans ?_ (add_le_add le_rfl (add_le_add ca
    (mul_le_mul_of_nonneg_left cb (Nat.cast_nonneg d))))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  let D := if arch w then (Fintype.card T : ℝ) + 1 else 1
  have hd : 1 ≤ D := by unfold D; split <;> simp
  have hd0 : 0 < D := by linarith
  have hc0 : 0 < C w := lt_of_lt_of_le zero_lt_one (hc w)
  have hb0 : 0 < B w := lt_of_lt_of_le zero_lt_one (hb w)
  have h := shift_poly_local (ab w) (pos w) (arch w) (tri w) a x e d he
    (C w) (B w) (hc w) (hb w) (hac w) (hxb w)
  have logBound : max 0 (Real.log (ab w (∑ t, a t * ∏ i, x i ^ e t i))) ≤
      Real.log (D * (C w * B w ^ d)) := by
    have h0 := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hd
      (one_le_mul_of_one_le_of_one_le (hc w) (one_le_pow₀ (hb w) (n := d))))
    refine max_le h0 ?_
    rcases (pos w (∑ t, a t * ∏ i, x i ^ e t i)).eq_or_lt with hz | hz
    · rw [← hz, Real.log_zero]
      exact h0
    exact Real.log_le_log hz h
  rw [Real.log_mul hd0.ne' (mul_pos hc0 (pow_pos hb0 d)).ne',
    Real.log_mul hc0.ne' (pow_pos hb0 d).ne', Real.log_pow] at logBound
  refine (mul_le_mul_of_nonneg_left logBound (hw w)).trans_eq ?_
  dsimp [D]
  ring

theorem shift_poly_det_height (ab : W → K →*₀ ℝ) (wt : W → ℝ)
    (hw : ∀ w, 0 ≤ wt w) (pos : ∀ w x, 0 ≤ ab w x)
    (neg : ∀ w x, ab w (-x) = ab w x)
    (arch : W → Bool) (tri : ∀ w x y, ab w (x+y) ≤
      if arch w then ab w x + ab w y else max (ab w x) (ab w y))
    (M : Matrix I I K) (a : I → I → T → K) (x : U → K)
    (e : I → I → T → U → ℕ) (d : ℕ)
    (hm : ∀ i j, M i j = ∑ t, a i j t * ∏ u, x u ^ e i j t u)
    (he : ∀ i j t, ∑ u, e i j t u ≤ d) (A H : ℝ)
    (ha : ∀ i j t, (∑ w, wt w * max 0 (Real.log (ab w (a i j t)))) ≤ A)
    (hx : ∀ u, (∑ w, wt w * max 0 (Real.log (ab w (x u)))) ≤ H) :
    (∑ w, wt w * max 0 (Real.log (ab w M.det))) ≤
      (∑ w, wt w * Real.log (if arch w then (Fintype.card (Equiv.Perm I) : ℝ) else 1)) +
      (Fintype.card I : ℝ) * ((Fintype.card I : ℝ)^2 *
      ((∑ w, wt w * Real.log (if arch w then (Fintype.card T : ℝ) + 1 else 1)) +
      ((Fintype.card T : ℝ) * A + (d : ℝ) * ((Fintype.card U : ℝ) * H)))) := by
  refine shift_det_height ab wt hw pos neg arch tri M _ ?_
  intro i j
  simp only [hm i j]
  exact shift_poly_height ab wt hw pos arch tri (a i j) x (e i j) d (he i j) A H
    (ha i j) hx

end Q484.Main
