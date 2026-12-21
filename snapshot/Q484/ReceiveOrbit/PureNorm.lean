import Q484.QuantFull.PureSourceNorm
import Q484.ChartPhysical.MixedRetained
import Q484.QuantFull.PureSourcePhase
import Q484.MixedFull.MarkedDirectionBound

namespace Q484.QuantTheta
open Filter Q484.CompareFull Q484.ChartPhysical Q484.Mixed Q484.Readout Q484.Main
open Q484.FourierCut Q484.Scales Q484.Smooth Q484.Arch
open scoped Classical

theorem pureNorm {m deg : ℕ → ℕ} (scale : PaperScale m deg)
    {α : ℝ} (hα : 0 ≤ α) {n dim l : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T)) (d₀ : ℕ) :
    ∀ᶠ j in atTop, ∀ freq : BoundedFrequency l (m j),
      ∀ lin : (Fin l → ℂ) →L[ℂ] ℂ,
      ‖lin‖ ≤ precision α (m j) (deg j) * smoothR (m j) ^ (d₀+6) →
      ‖pureColumnLinear e ιe freq + lin‖ ≤
        precision α (m j) (deg j) * smoothR (m j) ^ (d₀+7) := by
  filter_upwards [scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually
      (eventually_ge_atTop ((dim:ℝ) * Fintype.card T * (2 * Real.pi) + 1))]
    with j hd hr hc
  intro freq lin hlin
  have hR : 1 ≤ smoothR (m j) := hr
  have hm : (m j:ℝ) ≤ precision α (m j) (deg j) * smoothR (m j) ^ (d₀+6) := by
    unfold precision
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by exact_mod_cast hd) (by positivity)) (one_le_pow₀ hR))
  refine (norm_add_le _ _).trans ((add_le_add (pureColumnNorm e ιe freq) hlin).trans ?_)
  rw [show d₀+7 = (d₀+6)+1 by omega, pow_succ _ (d₀+6),
    ← mul_assoc (precision α (m j) (deg j)) _ (smoothR (m j)),
    mul_comm (_ * smoothR (m j) ^ (d₀+6)) (smoothR (m j))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc ((Nat.cast_nonneg _).trans hm))
  rw [add_mul, one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hm (by positivity)) le_rfl

theorem pureNormFreq {m deg : ℕ → ℕ} (scale : PaperScale m deg)
    {α : ℝ} (hα : 0 ≤ α) {n dim l : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T)) (d₀ : ℕ) :
    ∀ᶠ j in atTop, ∀ freq : BoundedFrequency l (m j),
      ‖pureColumnLinear e ιe freq + torusGridLinear ιe (sourceTorusFreq ιe freq)‖ ≤
        precision α (m j) (deg j) * smoothR (m j) ^ (d₀+7) := by
  filter_upwards [pureNorm scale hα e ιe d₀,
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually
      (eventually_ge_atTop ((Fintype.card T:ℝ) * (2 * Real.pi)))]
    with j h hd hr hc
  intro freq
  apply h freq
  refine (torusGridLinear_norm ιe _ (sourceTorusFreqBudget ιe freq)).trans ?_
  have hR : 1 ≤ smoothR (m j) := hr
  have hp : (m j:ℝ) ≤ precision α (m j) (deg j) :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by exact_mod_cast hd) (by positivity))
  rw [mul_comm (Fintype.card T:ℝ), mul_assoc]
  exact mul_le_mul hp (le_trans hc (le_self_pow₀ hR (by omega))) (by positivity)
    ((Nat.cast_nonneg _).trans hp)

end Q484.QuantTheta
