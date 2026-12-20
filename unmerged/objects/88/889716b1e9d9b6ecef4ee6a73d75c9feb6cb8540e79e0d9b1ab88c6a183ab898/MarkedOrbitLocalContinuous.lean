import Q484.HeightFull.ChosenLongParamNorm
import Q484.HeightFull.RankAnalyticLift
namespace Q484.Height
open Q484.HeightDisk PowerSeries Filter Topology
open scoped Classical
local instance orbitContinuousPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable (B : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
local notation "E" => WeierstrassCurve.map B (Int.castRingHom ℚ_[p.val])
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
theorem markedOrbitLocalContinuous [(E).IsElliptic]
    [top : TopologicalSpace (bernardiFibre B p)] [IsTopologicalAddGroup (bernardiFibre B p)]
    (ht : top = rankProjectiveTopology B p)
    (W T : PowerSeries ℚ_[p.val]) (hw : LongWEquation E W)
    (hf : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (m : ℕ) (hm : 0 < m) (log : bernardiFibre B p →+ ℚ_[p.val])
    (law : ∀ n : ℕ, m ∣ n → ∀ A : bernardiFibre B p,
      ‖log (n • A)‖ ≤ ((p.val:ℝ)^10)⁻¹ ∧ n • A = longGroupPoint E W T (log (n • A))) :
    Continuous log := by
  let Y := fun A : bernardiFibre B p => if A = 0 then 1 else bernardiActualY B p.val A
  let Z := fun A : bernardiFibre B p => if A = 0 then (0 : ℚ_[p.val]) else 1
  have cx := (rankConeChart (bernardiActualX B p.val) Y Z ht 0 (by simp [Y])).2.1
  have cp : ContinuousAt (longAffineParam E : bernardiFibre B p → ℚ_[p.val]) 0 := by
    have eq : (longAffineParam E : bernardiFibre B p → ℚ_[p.val]) =
        fun a => -(bernardiActualX B p.val a / Y a) := by
      funext a
      cases a with
      | zero => exact (show (0:ℚ_[p.val]) = -(0 / Y 0) by simp)
      | some x y h =>
        have ne : WeierstrassCurve.Affine.Point.some x y h ≠ 0 := by simp
        simp only [Y,if_neg ne]
        exact neg_div y x
    rw [eq]
    exact cx.neg
  have cm : Continuous (fun a : bernardiFibre B p => m • a) := by fun_prop
  have lt : Tendsto (fun a : bernardiFibre B p => longAffineParam E (m • a)) (𝓝 0) (𝓝 0) := by
    have h := cm.tendsto 0
    change Tendsto (fun a : bernardiFibre B p => m • a) (𝓝 0) (𝓝 (m • (0 : bernardiFibre B p))) at h
    rw [show m • (0 : bernardiFibre B p) = 0 from nsmul_zero m] at h
    exact cp.tendsto.comp h
  have lm : Tendsto (fun a : bernardiFibre B p => log (m • a)) (𝓝 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply (tendsto_zero_iff_norm_tendsto_zero.mp lt).congr'
    filter_upwards with a
    obtain ⟨hs,he⟩ := law m (dvd_refl m) a
    have hp := p.property.pos
    have hb := hs.trans (inv_anti₀ (by positivity : 0 < (p.val:ℝ)^6)
      (pow_le_pow_right₀ (by exact_mod_cast p.property.one_le) (by decide : 6 ≤ 10)))
    exact (congrArg (fun A => ‖longAffineParam E A‖) he).trans
      (longGroupPoint_param_norm p.val E W T
        (IsUltrametricDist.norm_intCast_le_one _ B.a₁)
        (IsUltrametricDist.norm_intCast_le_one _ B.a₂)
        (IsUltrametricDist.norm_intCast_le_one _ B.a₃)
        (IsUltrametricDist.norm_intCast_le_one _ B.a₄)
        (IsUltrametricDist.norm_intCast_le_one _ B.a₆) hw hf _ hb)
  have l := lm.div_const (m : ℚ_[p.val])
  have hn : (m : ℚ_[p.val]) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [map_nsmul,nsmul_eq_mul,mul_div_cancel_left₀ _ hn,zero_div] at l
  apply continuous_iff_continuousAt.mpr
  intro a
  have sub := (continuous_id.sub (continuous_const (y := a))).tendsto a
  simp only [id_eq,sub_self] at sub
  have h := (l.comp sub).add (tendsto_const_nhds (x := log a))
  simpa [Function.comp_def,map_sub] using h
#print axioms markedOrbitLocalContinuous
end Q484.Height





