import Q484.HeightComplex.MarkedContour
namespace Q484.Height.FW
variable {P : Periods} {S : Finset ℂ} {r : ℝ} {F G : ℂ → ℂ} {z w c d : ℂ}

theorem markedCircleContinuous (h : 0 < r)
    (hd : ∀ u ∈ S, ∀ v ∈ S, ∀ k, u ≠ v ∨ k ≠ 0 → 2*r < ‖u-v-period P k‖)
    (hf : extraPole P S r F z c) (u : ℂ) (hu : u ∈ S) :
    ContinuousOn F (Metric.sphere u r) := by
  intro x hx
  rw [Metric.mem_sphere,dist_eq_norm] at hx
  have hm : offMarks P S x := by
    intro v hv k e
    by_cases ne : u ≠ v ∨ k ≠ 0
    · have a := hd u hu v hv k ne
      rw [← e,show u-v-(x-v) = -(x-u) by ring,norm_neg,hx] at a
      linarith
    · push Not at ne
      obtain ⟨rfl,rfl⟩ := ne
      rw [e] at hx
      simp [period] at hx
      linarith
  refine (hf.2.1 x hm ?_).continuousAt.continuousWithinAt
  intro k e
  rcases hf.1 with ha | ⟨hz,_⟩
  · have a := ha u hu k
    rw [← e,show z-u-(z-x) = x-u by ring,hx] at a
    linarith
  · apply hm z hz (-k)
    rw [show period P (-k) = -period P k by simp [period]; ring,← e]
    ring

theorem markedCircleDiff (h : 0 < r)
    (hd : ∀ u ∈ S, ∀ v ∈ S, ∀ k, u ≠ v ∨ k ≠ 0 → 2*r < ‖u-v-period P k‖)
    (hf : extraPole P S r F z c) (hg : extraPole P S r G w d) (u : ℂ) (hu : u ∈ S) :
    circleIntegral (fun t => F t - G t) u r = circleIntegral F u r - circleIntegral G u r := by
  exact circleIntegral.integral_sub ((markedCircleContinuous h hd hf u hu).circleIntegrable h.le)
    ((markedCircleContinuous h hd hg u hu).circleIntegrable h.le)
#print axioms markedCircleDiff
end Q484.Height.FW
