import Q484.Local.GroupRankNormalized
import Q484.Local.FullBall

namespace Q484.Refs25
open NumberField Q484.Local Module
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem finiteBallWeight (v : FinitePlace K) (r : ℝ) (hr : 0 < r) :
    groupRankDegree v / finrank ℚ K * Real.logb 2 (r ^ (groupRankDegree v)⁻¹) =
      (Real.log r / finrank ℚ K) / Real.log 2 := by
  rw [Real.logb, Real.log_rpow hr]
  have hd := (groupRankDegree_pos v).ne'
  simp only [div_eq_mul_inv]
  calc
    _ = (groupRankDegree v * (groupRankDegree v)⁻¹) *
        (Real.log r * (finrank ℚ K : ℝ)⁻¹ * (Real.log 2)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hd, one_mul]

theorem finiteBallClosed (v : FinitePlace K) (x : K) (r : ℝ) (hr : 0 ≤ r) :
    groupRankAbs v x ≤ r ^ (groupRankDegree v)⁻¹ ↔ v x ≤ r := by
  exact Real.rpow_le_rpow_iff (v.val.nonneg x) hr (inv_pos.mpr (groupRankDegree_pos v))

/-- Fan–Wan, hexagon:2612.01654v1, §5.1, Lemma 5.2, p.24. -/
def FanWanWeighted : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : Finset (FinitePlace F))
    (center : FinitePlace F → F) (ρ : FinitePlace F → ℝ)
    (c : InfinitePlace F → ℂ) (r : InfinitePlace F → ℝ),
    (∀ v ∈ s, ∃ b : F, b ≠ 0 ∧ groupRankAbs v b = ρ v) →
    (∀ w, w.IsReal → (c w).im = 0) → (∀ w, 0 < r w) →
    Real.logb 2 ((finrank ℚ F : ℝ) * Q484.Division.rootDiscr F) ≤
      (∑ w : InfinitePlace F, (w.mult : ℝ) / finrank ℚ F * Real.logb 2 (r w)) +
      ∑ v ∈ s, groupRankDegree v / finrank ℚ F * Real.logb 2 (ρ v) →
    ∃ x : F, (∀ v ∉ s, groupRankAbs v x ≤ 1) ∧
      (∀ v ∈ s, groupRankAbs v (x - center v) ≤ ρ v) ∧
      ∀ w : InfinitePlace F, ‖w.embedding x - c w‖ ≤ r w

theorem ball_of_weighted (h : FanWanWeighted) (F : Type) [Field F] [NumberField F] :
    complexBallApproximation F := by
  intro s center radius c r hv hc hr hsum
  have hpos : ∀ v ∈ s, 0 < radius v := by
    intro v hvs
    obtain ⟨b,hb,he⟩ := hv v hvs
    rw [← he]
    exact v.val.pos hb
  have hbound := (div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hsum
  rw [add_div, Finset.sum_div, Finset.sum_div] at hbound
  obtain ⟨x,hout,hin,hw⟩ := h F s center
    (fun v => radius v ^ (groupRankDegree v)⁻¹) c r (by
      intro v hvs
      obtain ⟨b,hb,he⟩ := hv v hvs
      exact ⟨b,hb,by unfold groupRankAbs; rw [he]⟩) hc hr (by
        apply hbound.trans
        apply le_of_eq
        congr 1
        · apply Finset.sum_congr rfl
          intro w _
          rw [Real.logb, mul_div_assoc]
        · apply Finset.sum_congr rfl
          intro v hvs
          exact (finiteBallWeight v _ (hpos v hvs)).symm)
  refine ⟨x, ?_, ?_, hw⟩
  · intro v hvs
    apply (finiteBallClosed v x 1 zero_le_one).mp
    simpa only [Real.one_rpow] using hout v hvs
  · intro v hvs
    exact (finiteBallClosed v _ _ (hpos v hvs).le).mp (hin v hvs)

#print axioms ball_of_weighted
end Q484.Refs25
