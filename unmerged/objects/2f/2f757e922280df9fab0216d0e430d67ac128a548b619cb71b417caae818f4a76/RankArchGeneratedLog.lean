import Q484.Height.BernardiBranchMap
import Q484.HeightFull.MarkedOrbitLocalInput
import Q484.HeightFull.MarkProject
namespace Q484.HeightFull
open Q484.Height Q484.Mixed NormedSpace Filter Topology
set_option maxHeartbeats 1800000
theorem rankArchGeneratedLog (p : ℕ) [hp : Fact p.Prime]
    (l : ℚ_[p]ˣ →* Multiplicative ℚ_[p]) (hl : NormalizedLog p (RingHom.id ℚ_[p]) l)
    (logp : ℚ_[p] → ℚ_[p]) (hlog : logp p = 0)
    (hmul : ∀ x y : ℚ_[p], x ≠ 0 → y ≠ 0 → logp (x*y) = logp x + logp y)
    (he : ∀ y : ℚ_[p], ‖y‖ ≤ twistRadius p → logp (exp y) = y)
    (a : ℚ_[p]) (ha : a ≠ 0) :
    bernardiUpperLog l a = logp a := by
  have hone : logp 1 = 0 := by
    have h := hmul 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm
  let g : ℚ_[p]ˣ →* Multiplicative ℚ_[p] :=
    { toFun := fun x => Multiplicative.ofAdd (logp (x : ℚ_[p]))
      map_one' := congrArg Multiplicative.ofAdd hone
      map_mul' := fun x y => congrArg Multiplicative.ofAdd (hmul _ _ x.ne_zero y.ne_zero) }
  have hlg : l = g := by
    unfold NormalizedLog at hl
    apply bernardi_log_comparison p
    · intro x hx
      have h := hl.self_of_nhds x 1 (by simp [hx])
      rw [h]
      change Multiplicative.ofAdd (0 : ℚ_[p]) = Multiplicative.ofAdd (logp (x : ℚ_[p]))
      rw [hx,hlog]
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
    have hr : 0 < twistRadius p := by unfold twistRadius; split <;> positivity

    filter_upwards [hl,Metric.ball_mem_nhds (0 : ℚ_[p]) hr] with d hd hmem x hx
    have hn : ‖d‖ < twistRadius p := by simpa only [Metric.mem_ball,dist_zero_right] using hmem
    rw [hd x 0 (by simp [hx])]
    change Multiplicative.ofAdd d = Multiplicative.ofAdd (logp (x : ℚ_[p]))
    rw [hx,he d hn.le]
  rw [bernardiUpperLog,dif_neg ha,hlg]
  rfl
#print axioms rankArchGeneratedLog
end Q484.HeightFull
