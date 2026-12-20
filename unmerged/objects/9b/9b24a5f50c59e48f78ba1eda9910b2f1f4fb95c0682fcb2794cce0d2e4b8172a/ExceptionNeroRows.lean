import Q484.Crystal.ExceptionFourLiouvilleRows
import Q484.MixedSlots.RowStage

namespace Q484.Crystal
open Filter Q484.General Q484.Scales Q484.Stopping Q484.MixedSlots Q484.Main

theorem exceptionNeroRows {ι : Type} [Fintype ι] [DecidableEq ι]
    {e : ι} {h : ι → ℂ} {G : Set (ι → ℤ)} {k p b d : ℕ}
    {j q : ℕ → ℕ} {P : ℕ → Finset ℕ} (hb : 0 < b)
    (size : Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop)
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e h G k p b d r (j r) (q r) (P r))
    (A : (ι → ℂ) →L[ℂ] (ι → ℂ)) (ha : ∀ i, IsAlgebraic ℚ (A h i)) :
    ∀ᶠ r in atTop,
      let F := stageSystem h G d (level b d) (cutoff b) r (j r)
      (∀ v ∈ equationSpace ℂ F, A v ∈ equationSpace ℂ F) →
      Metric.infDist h (equationSpace ℂ F : Set _) ≤
        ((2:ℝ)^(stageSize d (level b d r) (j r))^5)⁻¹ →
      A h ∈ equationSpace ℂ F := by
  obtain ⟨N, bound⟩ := exceptionFourLiouvilleRows A ha
  filter_upwards [sel, slotRowStage hb sel, size.eventually (eventually_ge_atTop N)]
    with r hr bits big
  intro F stable close
  apply bound big stable close
  intro f hf i
  exact (slotRowBounds hr f hf i).trans (pow_le_pow_right₀ (by norm_num) bits)

#print axioms exceptionNeroRows
end Q484.Crystal
