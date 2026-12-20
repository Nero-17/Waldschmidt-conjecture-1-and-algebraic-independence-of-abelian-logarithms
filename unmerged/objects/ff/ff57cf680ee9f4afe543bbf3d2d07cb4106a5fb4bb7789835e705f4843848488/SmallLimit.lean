import Mathlib

open Filter Asymptotics

namespace Q484.Unnumbered20

/-- The index may include the node, with the filter pulled back from the layer. -/
theorem small_limit {ι : Type*} {l : Filter ι} {B m : ι → ℕ} {D : ι → ℝ}
    (hD : Tendsto D l atTop)
    (hB : (fun i => Real.log (B i : ℝ)) =o[l] (fun i => Real.log (D i)))
    (hm : (fun i => Real.log (D i)) =o[l] (fun i => Real.log (m i : ℝ)))
    (e : ℕ) :
    ((fun i => Real.log ((B i : ℝ) ^ e)) =o[l] (fun i => Real.log (m i : ℝ))) ∧
      ∀ᶠ i in l, 1 < D i ∧ 9 * Real.log (B i : ℝ) ≤ Real.log (D i) := by
  constructor
  · simpa only [Real.log_pow] using ((hB.trans hm).const_mul_left (e : ℝ))
  · filter_upwards [hD.eventually (eventually_gt_atTop (1 : ℝ)),
        (hB.const_mul_left (9 : ℝ)).bound (by norm_num : (0 : ℝ) < 1)] with i hi hb
    refine ⟨hi, ?_⟩
    change ‖9 * Real.log (B i : ℝ)‖ ≤ 1 * ‖Real.log (D i)‖ at hb
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.log_pos hi)] at hb
    exact (le_abs_self _).trans hb

#print axioms small_limit
end Q484.Unnumbered20

namespace Q484.Unnumbered20

theorem small_limit_varying {ι : Type*} {l : Filter ι} {B m : ι → ℕ} {D : ι → ℝ}
    (hD : Tendsto D l atTop)
    (hB : (fun i => Real.log (B i : ℝ)) =o[l] (fun i => Real.log (D i)))
    (hm : (fun i => Real.log (D i)) =o[l] (fun i => Real.log (m i : ℝ)))
    (e : ι → ℕ) (he : ∀ i, e i ≤ 9) :
    ((fun i => Real.log ((B i : ℝ) ^ e i)) =o[l] (fun i => Real.log (m i : ℝ))) ∧
      ∀ᶠ i in l, 1 < D i ∧ 9 * Real.log (B i : ℝ) ≤ Real.log (D i) := by
  obtain ⟨h, hd⟩ := small_limit (B := B) (m := m) hD hB hm 9
  refine ⟨isLittleO_iff.mpr fun c hc => ?_, hd⟩
  filter_upwards [h.bound hc] with i hi
  refine le_trans ?_ hi
  simp only [Real.log_pow, norm_mul, Real.norm_eq_abs, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he i) (abs_nonneg _)

#print axioms small_limit_varying
end Q484.Unnumbered20

