import JAAEntry
import JAANumberPF

namespace Q484.Main
open Finset NumberField
open scoped Classical

variable {K U W T I : Type} [Field K] [Fintype U] [Fintype W]

-- Q484 line 922: choose the same affine chart at every place.
theorem shift_chart_choice (ab : W → K →*₀ ℝ) (x : U → K) (hx : x ≠ 0) :
    ∃ k : U, x k ≠ 0 ∧ x k / x k = 1 ∧
      ∃ j : W → U, ∀ w i, ab w (x i) ≤ ab w (x (j w)) := by
  have hex : ∃ k, x k ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨k, hk⟩ := hex
  have hmax (w : W) := Finset.exists_max_image (univ : Finset U)
    (fun i => ab w (x i)) ⟨k, mem_univ k⟩
  choose j hj using hmax
  exact ⟨k, hk, div_self hk, j, fun w i => (hj w).2 i (mem_univ i)⟩

theorem shift_ratio_local (ab : K →*₀ ℝ) (pos : ∀ y, 0 ≤ ab y)
    (x : U → K) (i k : U) (hk : x k ≠ 0) (M : ℝ) (hM : ∀ j, ab (x j) ≤ M) :
    max 0 (Real.log (ab (x i / x k))) ≤ Real.log M - Real.log (ab (x k)) := by
  have hp : 0 < ab (x k) := lt_of_le_of_ne (pos _) ((map_ne_zero ab).mpr hk).symm
  have hz := sub_nonneg.mpr (Real.log_le_log hp (hM k))
  refine max_le hz ?_
  by_cases hi : x i = 0
  · simpa only [hi, zero_div, map_zero, Real.log_zero] using hz
  · have hi' : 0 < ab (x i) := lt_of_le_of_ne (pos _) ((map_ne_zero ab).mpr hi).symm
    rw [map_div₀, Real.log_div hi'.ne' hp.ne']
    exact sub_le_sub (Real.log_le_log hi' (hM i)) le_rfl

theorem shift_ratio_height (ab : W → K →*₀ ℝ) (wt : W → ℝ)
    (hw : ∀ w, 0 ≤ wt w) (pos : ∀ w y, 0 ≤ ab w y)
    (x : U → K) (k : U) (hk : x k ≠ 0) (j : W → U)
    (hm : ∀ w i, ab w (x i) ≤ ab w (x (j w)))
    (pf : ∑ w, wt w * Real.log (ab w (x k)) = 0) (i : U) :
    (∑ w, wt w * max 0 (Real.log (ab w (x i / x k)))) ≤
      ∑ w, wt w * Real.log (ab w (x (j w))) := by
  calc
    _ ≤ ∑ w, wt w * (Real.log (ab w (x (j w))) - Real.log (ab w (x k))) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (shift_ratio_local (ab w) (pos w) x i k hk _ (hm w)) (hw w)
    _ = _ := by simp only [mul_sub, Finset.sum_sub_distrib, pf, sub_zero]

variable [NumberField K] [Fintype T] [Fintype I] [DecidableEq I]

theorem shift_chart_det_height (S : Finset (FinitePlace K))
    (pos : ∀ w y, 0 ≤ shiftPlaceAb S w y)
    (neg : ∀ w y, shiftPlaceAb S w (-y) = shiftPlaceAb S w y)
    (arch : InfinitePlace K ⊕ ↥S → Bool)
    (tri : ∀ w y z, shiftPlaceAb S w (y+z) ≤
      if arch w then shiftPlaceAb S w y + shiftPlaceAb S w z
      else max (shiftPlaceAb S w y) (shiftPlaceAb S w z))
    (x : U → K) (k : U) (hk : x k ≠ 0)
    (hs : ∀ v : FinitePlace K, v ∉ S → v (x k) = 1)
    (j : InfinitePlace K ⊕ ↥S → U)
    (hmax : ∀ w i, shiftPlaceAb S w (x i) ≤ shiftPlaceAb S w (x (j w)))
    (M : Matrix I I K) (a : I → I → T → K) (e : I → I → T → U → ℕ) (d : ℕ)
    (hm : ∀ i l, M i l = ∑ t, a i l t * ∏ u, (x u / x k) ^ e i l t u)
    (he : ∀ i l t, ∑ u, e i l t u ≤ d) (A H : ℝ)
    (ha : ∀ i l t, (∑ w, shiftPlaceWeight S w *
      max 0 (Real.log (shiftPlaceAb S w (a i l t)))) ≤ A)
    (hx : (∑ w, shiftPlaceWeight S w * Real.log (shiftPlaceAb S w (x (j w)))) ≤ H) :
    (∑ w, shiftPlaceWeight S w * max 0 (Real.log (shiftPlaceAb S w M.det))) ≤
      (∑ w, shiftPlaceWeight S w * Real.log
        (if arch w then (Fintype.card (Equiv.Perm I) : ℝ) else 1)) +
      (Fintype.card I : ℝ) * ((Fintype.card I : ℝ)^2 *
      ((∑ w, shiftPlaceWeight S w * Real.log (if arch w then (Fintype.card T : ℝ) + 1 else 1)) +
      ((Fintype.card T : ℝ) * A + (d : ℝ) * ((Fintype.card U : ℝ) * H)))) := by
  have hw : ∀ w, 0 ≤ shiftPlaceWeight S w := by
    intro w
    cases w with
    | inl v => exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    | inr v => exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  exact shift_poly_det_height (shiftPlaceAb S) (shiftPlaceWeight S) hw pos neg arch tri
    M a (fun u => x u / x k) e d hm he A H ha fun u =>
      (shift_ratio_height _ _ hw pos x k hk j hmax (shift_number_pf S _ hk hs) u).trans hx

end Q484.Main
