import Q484.HeightComplex.MarkedRainerCompact
namespace Q484.Height.FW
open Filter Topology Metric
set_option maxHeartbeats 900000
theorem chainResidueTranslate {P : Periods} {U : Finset ℂ} {H : ℂ → ℂ}
    (pair : ∀ x ∈ U, ∀ y ∈ U, ∀ k, x-y = period P k → x=y)
    (per : ∀ k x, offMarks P U x → H (x + period P k) = H x)
    (x : ℂ) (hx : x ∈ U) (k : ℤ × ℤ) :
    res H (x + period P k) = res H x := by
  obtain ⟨δ,pos,sep⟩ := hpPoleGap P (fun _ : Unit => U) (fun _ => pair)
  unfold res
  unfold Filter.limUnder
  apply congrArg Filter.lim
  apply Filter.map_congr
  filter_upwards [self_mem_nhdsWithin, eventually_lt_nhds pos |>.filter_mono nhdsWithin_le_nhds] with r hr hrδ
  have hr' : 0 < r := hr
  have shift : circleMap (x + period P k) r = fun θ => circleMap x r θ + period P k := by
    funext θ
    simp only [circleMap]
    ring
  have eq : circleIntegral H (x + period P k) r = circleIntegral (fun t => H (t + period P k)) x r := by
    unfold circleIntegral
    rw [shift]
    simp only [deriv_add_const]
  rw [eq]
  congr 1
  apply circleIntegral.integral_congr hr'.le
  intro t ht
  apply per
  intro y hy l e
  have hd : ‖t - x‖ = r := by simpa only [Metric.mem_sphere,dist_eq_norm] using ht
  have ne : x ≠ y ∨ l ≠ 0 := by
    by_contra! he
    rw [← he.1,he.2] at e
    have et : t-x = 0 := by simpa [period] using e
    rw [et,norm_zero] at hd
    exact hr'.ne hd
  have se := sep () x hx y hy l ne
  rw [← e, show x-y-(t-y) = -(t-x) by ring, norm_neg,hd] at se
  exact (not_lt.mpr se) hrδ
#print axioms chainResidueTranslate
end Q484.Height.FW
