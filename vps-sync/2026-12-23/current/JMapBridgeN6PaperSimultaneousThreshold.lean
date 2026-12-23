import JMapBridgeN6SimultaneousJetThreshold
import Q484.Scales.Paper

namespace Q484.PackSeven
open Filter Asymptotics Q484.Scales

/- N6Jet, TeX 842–881. Intersect the resulting event with the chart and Taylor
events for N6ChartRoundedJetSeries at n6PaperRoundedJetOperator. The original
chain must instantiate H,L,T,h,J from that same chart and discharge bH,bL,bT,
bProd,bJ at a common constant K. No second choice of M or jet cutoff is needed. -/
theorem n6PaperSimultaneousThreshold {m aux : ℕ → ℕ} (scale : PaperScale m aux)
    (d n : ℕ) (hn : 0 < n) (K : ℝ) (_hK : 0 < K) (H L T h J : ℕ → ℕ)
    (bH : ∀ᶠ j in atTop, (H j : ℝ) ≤ K * m j * smoothR (m j) ^ d)
    (bL : ∀ᶠ j in atTop, (L j : ℝ) ≤ K * m j * smoothR (m j) ^ d)
    (bT : ∀ᶠ j in atTop, (T j : ℝ) ≤ K * m j * smoothR (m j) ^ d)
    (bProd : ∀ᶠ j in atTop, (h j : ℝ) * (J j : ℝ) ≤ K * m j * smoothR (m j) ^ d)
    (bJ : ∀ᶠ j in atTop, (J j : ℝ) ≤ K * m j * smoothR (m j) ^ d) :
    let M := fun j => ⌈(m j : ℝ) * smoothR (m j) ^ (d + 1)⌉₊
    ∀ᶠ j in atTop, 8 * H j ≤ M j ∧ 2 * (L j + H j) ≤ M j ∧
      T j + n * Nat.clog 2 (J j + n) + h j * J j + 2 ≤ M j / 2 := by
  intro M
  have topR : Tendsto (fun j => smoothR (m j)) atTop atTop := smooth_top.comp scale.m_top
  have lower (j : ℕ) : (m j : ℝ) * smoothR (m j) ^ (d + 1) ≤ (M j : ℝ) :=
    Nat.le_ceil _
  have grow : Tendsto M atTop atTop := by
    apply tendsto_atTop_mono' atTop _ scale.m_top
    filter_upwards [topR.eventually (eventually_ge_atTop 1)] with j hj
    have hle : (m j : ℝ) ≤ (M j : ℝ) :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hj)).trans (lower j)
    exact_mod_cast hle
  have small (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
      (hb : ∀ᶠ j in atTop, f j ≤ K * m j * smoothR (m j) ^ d) :
      f =o[atTop] (fun j => (M j : ℝ)) := by
    refine isLittleO_iff.2 fun ε hε => ?_
    filter_upwards [hb, topR.eventually (eventually_ge_atTop (K / ε))] with j bj rj
    change K / ε ≤ smoothR (m j) at rj
    change ‖f j‖ ≤ ε * ‖(M j : ℝ)‖
    rw [Real.norm_of_nonneg (hf j), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have coeff := (div_le_iff₀ hε).mp rj
    have hr := smoothR_pos (m j)
    calc
      f j ≤ K * m j * smoothR (m j) ^ d := bj
      _ ≤ (smoothR (m j) * ε) * m j * smoothR (m j) ^ d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg _))
          (pow_nonneg hr.le _)
      _ = ε * ((m j : ℝ) * smoothR (m j) ^ (d + 1)) := by rw [pow_succ]; ring
      _ ≤ ε * (M j : ℝ) := mul_le_mul_of_nonneg_left (lower j) hε.le
  exact n6SimultaneousJetThreshold M H L T h J n hn grow
    (small (fun j => (H j : ℝ)) (fun _ => Nat.cast_nonneg _) bH)
    (small (fun j => (L j : ℝ)) (fun _ => Nat.cast_nonneg _) bL)
    (small (fun j => (T j : ℝ)) (fun _ => Nat.cast_nonneg _) bT)
    (small (fun j => (h j : ℝ) * (J j : ℝ))
      (fun _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) bProd)
    (small (fun j => (J j : ℝ)) (fun _ => Nat.cast_nonneg _) bJ)

#print axioms n6PaperSimultaneousThreshold
end Q484.PackSeven
