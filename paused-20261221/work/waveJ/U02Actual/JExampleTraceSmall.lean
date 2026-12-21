import JExampleTraceBudget
open Filter Asymptotics
namespace Q484.Unnumbered20

theorem exampleTraceSmallN6 (D q t : ℕ → ℕ) (scale height field logPrime : ℕ → ℝ)
    (a : ℝ) (hscale : ∀ᶠ i in atTop, 0 ≤ scale i)
    (hq : (fun i => (q i : ℝ)) =o[atTop] (fun i => (D i : ℝ) ^ (-a) * scale i))
    (ht : (fun i => (t i : ℝ) * height i) =o[atTop] (fun i => (q i : ℝ)))
    (hf : field =o[atTop] (fun i => (q i : ℝ)))
    (hp : logPrime =o[atTop] scale) :
    ∀ᶠ i in atTop,
      logPrime i ≤ scale i / 6 ∧
      field i ≤ (D i : ℝ) ^ (-a) * scale i / 18 ∧
      (q i : ℝ) ≤ (D i : ℝ) ^ (-a) * scale i / 36 ∧
      (t i : ℝ) * height i ≤ (q i : ℝ) := by
  filter_upwards [hscale, hq.def (show (0 : ℝ) < 1/36 by norm_num),
    ht.def (show (0 : ℝ) < 1 by norm_num), hf.def (show (0 : ℝ) < 1 by norm_num),
    hp.def (show (0 : ℝ) < 1/6 by norm_num)] with i hs hq' ht' hf' hp'
  have hw : 0 ≤ (D i : ℝ) ^ (-a) * scale i :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hs
  simp only [Real.norm_eq_abs, abs_of_nonneg hw, abs_of_nonneg hs,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (q i)), one_mul] at hq' ht' hf' hp'
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hp', le_abs_self (logPrime i)]
  · linarith only [hf', hq', hw, le_abs_self (field i)]
  · linarith only [hq']
  · exact (le_abs_self _).trans ht'
#print axioms exampleTraceSmallN6
end Q484.Unnumbered20
