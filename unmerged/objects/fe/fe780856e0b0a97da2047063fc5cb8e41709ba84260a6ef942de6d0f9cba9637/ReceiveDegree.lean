import Q484.QuantFull.EventualSourceControls

namespace Q484.QuantTheta
open Q484.CompareFull Q484.ChartPhysical Q484.Mixed Q484.Readout Q484.Main Q484.FourierCut
open Q484.Scales Q484.Smooth Filter MvPolynomial
open scoped Classical
set_option maxHeartbeats 3500000

theorem eventualReceiveDegree
    {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) {α : ℝ} (hα : 0 ≤ α) (d : ℕ) :
    ∀ᶠ j in atTop,
      let m := seq j
      let R := smoothR m
      let P := precision α m (deg j)
      let degQ := ⌊(m:ℝ)*R^(d+3)⌋₊
      (⌈42*P⌉₊:ℝ) ≤ P*R ∧ (⌈42*P⌉₊:ℝ) ≤ P*R^(d+6) ∧ (degQ:ℝ) ≤ P*R^(d+6) ∧
      ∀ {F σ : Type} [Field F] (q : MvPolynomial σ F),
      (q.totalDegree:ℝ) ≤ (m:ℝ)*R^(d+3) →
      (∀ τ : F →+* ℂ, Real.log (1 + ∑ a ∈ q.support, ‖τ (q.coeff a)‖) ≤ (m:ℝ)*R^(d+3)) →
      q.totalDegree ≤ degQ ∧ ∀ τ : F →+* ℂ, simplexMass (MvPolynomial.map τ q) ≤ (2:ℝ)^(P * R^(d+6)) := by
  have hm : Tendsto (fun i => (seq i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp scale.m_top
  filter_upwards [hm.eventually (eventually_ge_atTop 1), scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 43)] with j hm1 hdeg hr
  intro m R P degQ
  have hr43 : 43 ≤ R := hr
  have hR : 2 ≤ R := by linarith
  have hr1 : 1 ≤ R := by linarith
  have hp : (m:ℝ) ≤ P := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (by exact_mod_cast hdeg) (by positivity : 0 ≤ 2*α))
  have hh : (m:ℝ)*R^(d+3)*2 ≤ P*R^(d+6) := by
    rw [mul_assoc]
    exact mul_le_mul hp ((mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ R^(d+3))).trans
      (by rw [← pow_succ]; exact pow_le_pow_right₀ hr1 (by omega))) (by positivity)
      ((Nat.cast_nonneg _).trans hp)
  have hmR : (m:ℝ)*R^(d+3) ≤ P*R^(d+6) :=
    (le_mul_of_one_le_right (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans hh
  have hp1 : 1 ≤ P := le_trans (show 1 ≤ (m:ℝ) from hm1) hp
  have cut : (⌈42*P⌉₊:ℝ) ≤ P*R := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 42*P)).le.trans ?_
    nlinarith only [hp1, mul_le_mul_of_nonneg_left hr43 (by positivity : 0 ≤ P)]
  refine ⟨cut, cut.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hr1 (by omega))
    (by positivity)), (Nat.floor_le (by positivity)).trans hmR, ?_⟩
  · intro F σ fld q hq hlog
    refine ⟨Nat.le_floor hq, ?_⟩
    intro τ
    have ha := hlog τ
    have hn : 0 ≤ ∑ a ∈ q.support, ‖τ (q.coeff a)‖ := by positivity
    simp only [simplexMass, support_map_of_injective q τ.injective, coeff_map]
    refine (le_add_of_nonneg_left zero_le_one).trans ?_
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    have h2 := mul_le_mul_of_nonneg_right (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
      (show 0 ≤ P * R^(d+6) from (by positivity : 0 ≤ (m:ℝ)*R^(d+3)).trans hmR)
    linarith only [ha,hh,h2]

#print axioms eventualReceiveDegree
end Q484.QuantTheta

