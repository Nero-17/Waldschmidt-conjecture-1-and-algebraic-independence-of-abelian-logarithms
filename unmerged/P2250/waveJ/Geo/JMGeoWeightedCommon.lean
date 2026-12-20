import JLGeoBallCommon
import BallNormalization
open NumberField Q484.Local Module
open scoped Classical
namespace Q484.Refs25

/-- Fan–Wan §5.1 Lemma 5.2, p.24. The minimizer can vary with v. -/
theorem commonWeightIff (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] [Nonempty I]
    (s : Finset (FinitePlace K)) 
    (radius : I → FinitePlace K → ℝ) 
    (r : InfinitePlace K → ℝ)
    (hr : ∀ i, ∀ v ∈ s, ∃ b : K, b ≠ 0 ∧ v b = radius i v)
 : (Real.logb 2 ((finrank ℚ K : ℝ) * Q484.Division.rootDiscr K) ≤
      (∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.logb 2 (r w)) +
      ∑ v ∈ s, groupRankDegree v / finrank ℚ K * Real.logb 2
        (Finset.univ.inf' Finset.univ_nonempty (fun i : I => radius i v ^ (groupRankDegree v)⁻¹))) ↔ (ballThreshold K ≤
      (∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) +
      ∑ v ∈ s, Real.log (Finset.univ.inf' Finset.univ_nonempty
        (fun i : I => radius i v)) / finrank ℚ K) := by
  have he : (∑ v ∈ s, groupRankDegree v / finrank ℚ K * Real.logb 2
        (Finset.univ.inf' Finset.univ_nonempty (fun i : I => radius i v ^ (groupRankDegree v)⁻¹))) =
      ∑ v ∈ s, (Real.log (Finset.univ.inf' Finset.univ_nonempty
        (fun i : I => radius i v)) / finrank ℚ K) / Real.log 2 := by
    apply Finset.sum_congr rfl
    intro v hv
    obtain ⟨i,hi,least⟩ := Finset.exists_min_image (Finset.univ : Finset I)
      (fun j => radius j v) Finset.univ_nonempty
    obtain ⟨b,hb,eb⟩ := hr i v hv
    have pos : 0 < radius i v := by rw [← eb]; exact v.val.pos hb
    have em : Finset.univ.inf' Finset.univ_nonempty (fun j : I => radius j v) =
        radius i v := by
      apply le_antisymm (Finset.inf'_le _ hi)
      apply Finset.le_inf'
      exact least
    have ep : Finset.univ.inf' Finset.univ_nonempty
        (fun j : I => radius j v ^ (groupRankDegree v)⁻¹) =
        radius i v ^ (groupRankDegree v)⁻¹ := by
      apply le_antisymm (Finset.inf'_le _ hi)
      apply Finset.le_inf'
      intro j hj
      exact Real.rpow_le_rpow pos.le (least j hj) (inv_pos.mpr (groupRankDegree_pos v)).le
    rw [em, ep]
    exact finiteBallWeight v _ pos
  rw [he]
  conv_rhs =>
    rw [← div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 2)),
      add_div, Finset.sum_div, Finset.sum_div]
  have ha : (∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.logb 2 (r w)) =
      ∑ w : InfinitePlace K, ((w.mult : ℝ) / finrank ℚ K * Real.log (r w)) / Real.log 2 := by
    apply Finset.sum_congr rfl
    intro w _
    rw [Real.logb, mul_div_assoc]
  rw [ha] <;> rfl

theorem weightedCommonFamilies (h : FanWan52)
    (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] [Nonempty I]
    (s : Finset (FinitePlace K)) (center : I → FinitePlace K → K)
    (radius : I → FinitePlace K → ℝ) (c : InfinitePlace K → ℂ)
    (r : InfinitePlace K → ℝ)
    (hr : ∀ i, ∀ v ∈ s, ∃ b : K, b ≠ 0 ∧ v b = radius i v)
    (compat : ∀ v ∈ s, ∀ i j, radius i v ≤ radius j v →
      v (center i v - center j v) ≤ radius j v)
    (hc : ∀ w, w.IsReal → (c w).im = 0) (hp : ∀ w, 0 < r w)
    (ht : Real.logb 2 ((finrank ℚ K : ℝ) * Q484.Division.rootDiscr K) ≤
      (∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.logb 2 (r w)) +
      ∑ v ∈ s, groupRankDegree v / finrank ℚ K * Real.logb 2
        (Finset.univ.inf' Finset.univ_nonempty (fun i : I => radius i v ^ (groupRankDegree v)⁻¹))) :
    ∃ x : K, (∀ v ∉ s, v x ≤ 1) ∧
      (∀ i, ∀ v ∈ s, v (x - center i v) ≤ radius i v) ∧
      ∀ w : InfinitePlace K, ‖w.embedding x - c w‖ ≤ r w := by
  exact simultaneous_finite_ball_families h K I s center radius c r hr compat hc hp
    ((commonWeightIff K I s radius r hr).mp ht)

end Q484.Refs25
