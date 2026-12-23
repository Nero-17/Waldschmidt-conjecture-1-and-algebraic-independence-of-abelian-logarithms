import Q484.HeightFull.RankStandardParam
import Q484.HeightFull.RankAnalyticChange
import Q484.HeightFull.MarkedOrbitLocalInverseSlope

namespace Q484.Height
open Filter Topology Q484.Signed
open scoped Classical
local instance u13InversePrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

private theorem u13InverseNorm (p : ℕ) [Fact p.Prime]
    {E : WeierstrassCurve ℚ_[p]} {P : PowerSeries ℚ_[p]} (D : SigmaFormalChart E P) :
    ∀ᶠ z in 𝓝 0, ‖bernardiInverseT p D z‖ = ‖z‖ := by
  have near := (Q484.HeightFull.bernardiInverseTSlope p D).eventually
    (Metric.ball_mem_nhds _ zero_lt_one)
  filter_upwards [eventually_nhdsWithin_iff.mp near] with z hz
  by_cases h : z = 0
  · rw [h,(bernardiInverseT_spec p D).2.1]
  have small : ‖bernardiInverseT p D z / z - 1‖ < 1 := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp (hz h)
  have eq : ‖bernardiInverseT p D z / z‖ = ‖(1 : ℚ_[p])‖ :=
    Padic.norm_eq_of_norm_sub_lt_right (by rw [norm_one]; exact small)
  rw [norm_div,norm_one,div_eq_iff (norm_ne_zero_iff.mpr h),one_mul] at eq
  exact eq

/-- The local inverse uses only the projective topology on the given fibre. -/
theorem u13_actual_log_inverse (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R) :
    letI := rankProjectiveTopology W p
    let l := bernardiActualLog W p.val d
    let T := fun P : bernardiFibre W p =>
      bernardiProjectiveT W p.val (bernardiActualX W p.val P) (bernardiActualY W p.val P)
    ∃ e : ℚ_[p.val] → bernardiFibre W p,
      e 0 = 0 ∧ l 0 = 0 ∧ T 0 = 0 ∧
      Tendsto e (𝓝 0) (𝓝 0) ∧ Tendsto l (𝓝 0) (𝓝 0) ∧
      (∀ᶠ P in 𝓝 0, e (l P) = P ∧ ‖l P‖ = ‖T P‖) ∧
      ∀ᶠ z in 𝓝 0, l (e z) = z := by
  letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
  let T := fun P : bernardiFibre W p =>
    bernardiProjectiveT W p.val (bernardiActualX W p.val P) (bernardiActualY W p.val P)
  let l := bernardiActualLog W p.val d
  let D := bernardiChartMap (algebraMap ℚ ℚ_[p.val]) d
  obtain ⟨x,y,z,cx,cy,cz,hx,hy,hz,lift⟩ := rankAnalyticLift W (fun _ => rfl) p
  have origin := bernardi_actual_topology W p.val x y z cx cy cz hx hy hz lift
  obtain ⟨u,w,hu,ut,tu,wy,hw,w0⟩ := rankStandardParam W p hW (fun _ => rfl)
  let t := fun P => -(bernardiActualX W p.val P / bernardiActualY W p.val P)
  have ht : Tendsto t (𝓝 0) (𝓝 0) := by simpa only [neg_zero] using origin.2.1.neg
  obtain ⟨v,hT,hv,vt,tv⟩ := rankAnalyticChange W p.val (bernardiActualX W p.val)
    (bernardiActualY W p.val) t u w ht hu ut tu (Eventually.of_forall fun _ => rfl) wy hw w0
  let e := v ∘ D.parameter
  obtain ⟨hc,h0,right,left⟩ := bernardiInverseT_spec p.val D
  have T0 : T 0 = 0 := by simp [T,bernardiProjectiveT,bernardiActualX]
  have l0 : l 0 = 0 := (congrArg (bernardiInverseT p.val D) T0).trans h0
  have hparam : Tendsto D.parameter (𝓝 0) (𝓝 0) := by
    have h := (D.inverse p.val).1.continuousAt.tendsto
    rw [(D.inverse p.val).2.2.1] at h
    exact h
  have hl : Tendsto l (𝓝 0) (𝓝 0) := by
    have h := hc.tendsto
    rw [h0] at h
    exact h.comp hT
  have back : ∀ᶠ P in 𝓝 0, e (l P) = P := by
    filter_upwards [hT.eventually right,vt] with P hp inv
    exact (congrArg v hp).trans inv
  have e0 : e 0 = 0 := (congrArg e l0.symm).trans back.self_of_nhds
  refine ⟨e,e0,l0,T0,hv.comp hparam,hl,back.and (hT.eventually (u13InverseNorm p.val D)),?_⟩
  filter_upwards [hparam.eventually tv,left] with z hz inv
  exact (congrArg (bernardiInverseT p.val D) hz).trans inv

#print axioms u13_actual_log_inverse
end Q484.Height
