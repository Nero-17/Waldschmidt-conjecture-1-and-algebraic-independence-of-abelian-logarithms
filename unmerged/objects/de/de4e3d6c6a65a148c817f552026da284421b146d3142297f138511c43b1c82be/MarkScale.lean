import Q484.ChartPhysical.MixedSourcePhase
import Q484.MixedFull.MarkedDirections
import Q484.Scales.Paper

namespace Q484.QuantTheta
open Filter Q484.Scales Q484.ChartPhysical Q484.Mixed Q484.Readout Q484.Main Q484.CompareFull Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 2500000

theorem markScale {n l : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    {m D : ℕ → ℕ} (scale : PaperScale m D) (ιe : Fin l ≃ Letter (Fin n ⊕ T)) (a : ℕ) :
    ∀ᶠ j in atTop, ∀ x : Fin n ⊕ T → ℤ, (∀ i, |(x i : ℝ)| ≤ (m j : ℝ)^a) →
      ∀ freq : BoundedFrequency l (m j), ∀ rad : ℝ, 0 ≤ rad → rad ≤ 1 →
      1 + ‖markLinear ιe‖ * ‖∑ r, (sourceTorusFreq ιe freq r : ℂ) * (x (.inr r) : ℂ)‖ *
        (1+rad) ≤ (2:ℝ)^⌈smoothR (m j)^2⌉₊ := by
  have ht : Tendsto (fun j => (m j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp scale.m_top
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (1 + ‖markLinear ιe‖ * Fintype.card T * 2)),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop ((a+2 : ℕ) : ℝ)),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (Real.log 2)),
    (scale.U_R 1 1 (a := 1) zero_lt_one).bound zero_lt_one] with j hm hc hr hl hu
  simp only [Function.comp_apply] at hl hr
  intro x hx freq rad hrad hrad'
  have hs : ‖∑ r, (sourceTorusFreq ιe freq r : ℂ) * (x (.inr r) : ℂ)‖ ≤
      (Fintype.card T : ℝ) * ((m j : ℝ) * (m j : ℝ)^a) := by
    refine (norm_sum_le _ _).trans ?_
    have hw (i : Fin l) : ‖(freq.val i : ℂ)‖ ≤ (m j : ℝ) := by
      simp only [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast freq.property i
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun (r : T) _ => show
        ‖(sourceTorusFreq ιe freq r : ℂ) * (x (.inr r) : ℂ)‖ ≤ (m j : ℝ) * (m j : ℝ)^a by
          rw [norm_mul, sourceTorusFreq, Int.cast_neg, norm_neg]
          have hxi : ‖(x (.inr r) : ℂ)‖ ≤ (m j : ℝ)^a := by rw [Complex.norm_intCast]; exact hx _
          exact mul_le_mul (hw _) hxi (norm_nonneg _) (by positivity)))
  have hX : 1 ≤ X (m j) := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
    (by simpa only [one_mul] using hl)
  have hXR : X (m j) ≤ smoothR (m j) := by
    have hp : X (m j) ≤ X (m j) ^ (10*1) := by
      simpa using pow_le_pow_right₀ hX (show 1 ≤ 10*1 by decide)
    refine hp.trans ((Nat.le_ceil _).trans ?_)
    simpa only [Real.rpow_one, one_mul, auxU, Real.norm_eq_abs, Nat.abs_cast,
      abs_of_pos (smoothR_pos _)] using hu
  calc
    _ ≤ 1 + ‖markLinear ιe‖ * ((Fintype.card T : ℝ) * ((m j : ℝ) * (m j : ℝ)^a)) * 2 := by
      gcongr
      linarith
    _ ≤ (m j : ℝ)^(a+1) + ‖markLinear ιe‖ * ((Fintype.card T : ℝ) * ((m j : ℝ) * (m j : ℝ)^a)) * 2 :=
      add_le_add (one_le_pow₀ hm) le_rfl
    _ = (1 + ‖markLinear ιe‖ * Fintype.card T * 2) * (m j : ℝ)^(a+1) := by ring
    _ ≤ (m j : ℝ) * (m j : ℝ)^(a+1) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (m j : ℝ)^(a+2) := by ring
    _ = ((2:ℝ)^X (m j))^(a+2) := by
      rw [X, Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le hm)]
    _ = (2:ℝ)^(X (m j)*((a+2:ℕ):ℝ)) := (Real.rpow_mul_natCast (by norm_num) _ _).symm
    _ ≤ (2:ℝ)^((⌈smoothR (m j)^2⌉₊ : ℕ) : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact (mul_le_mul hXR hr (by positivity) (smoothR_pos _).le).trans
        (by rw [← sq]; exact Nat.le_ceil _)
    _ = _ := Real.rpow_natCast _ _

#print axioms markScale
end Q484.QuantTheta

