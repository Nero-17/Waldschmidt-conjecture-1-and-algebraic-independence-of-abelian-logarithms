import Q484.Height.BernardiActualLog

namespace Q484.Height
open Filter Topology Q484.Signed PowerSeries
open scoped Classical
set_option maxHeartbeats 1600000

variable (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime]
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)

theorem u13_short_jet (n : ℕ) (hn : n < 5) :
    coeff n (d.t + C ((W.b₂ : ℚ) / 12) * d.w - X) = 0 := by
  let E := bernardiCurve W
  have dw := sigma_chart_derivative_w E d.t d.w d.zero_t d.zero_w d.equation d.tangent
  obtain ⟨⟨u,hu,evenU,hu0⟩,evenW⟩ :=
    sigma_ode_parity E.a₂ E.a₄ E.a₆ d.t d.w d.zero_t d.zero_w
      (by rw [d.tangent]; simp only [map_mul,map_ofNat]; ring)
      (by rw [dw]; simp only [map_mul,map_ofNat]; ring)
  have t1 : coeff 1 d.t = 1 := by
    change coeff (0+1) d.t = 1
    rw [hu,coeff_succ_X_mul,coeff_zero_eq_constantCoeff,hu0]
  obtain ⟨v,hv,hv0⟩ := sigma_chart_cubic E d.t d.w d.zero_t d.zero_w t1 d.equation
  have w1 : coeff 1 d.w = 0 := by rw [hv,coeff_X_pow_mul',if_neg (by decide)]
  have w3 : coeff 3 d.w = 1 := by
    rw [hv,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff,hv0]
  have t3 : coeff 3 d.t * 3 = -((W.b₂ : ℚ) / 4) := by
    have eq : derivative d.t = 1 - X ^ 2 *
        (C E.a₂ * u^2 + 2 * C E.a₄ * X^2 * u * v + 3 * C E.a₆ * X^4 * v^2) := by
      rw [d.tangent,hu,hv]
      dsimp only [E]
      ring
    have h := congrArg (coeff (R := ℚ) 2) eq
    rw [coeff_derivative,map_sub,coeff_one,coeff_X_pow_mul',if_pos le_rfl,
      Nat.sub_self,coeff_zero_eq_constantCoeff] at h
    norm_num [map_add,map_mul,map_pow,hu0,constantCoeff_X,constantCoeff_C] at h
    change coeff 3 d.t * 3 = -E.a₂
    linarith only [h]
  rw [map_sub,map_add,coeff_C_mul,coeff_X]
  interval_cases n
  · simp [coeff_zero_eq_constantCoeff,d.zero_t,d.zero_w]
  · simp [t1,w1]
  · have ht : coeff 2 d.t = 0 := by
      change coeff (1+1) d.t = 0
      rw [hu,coeff_succ_X_mul,evenU 1 (by decide)]
    norm_num [ht,evenW 2 (by decide)]
  · norm_num [w3]
    linarith
  · have ht : coeff 4 d.t = 0 := by
      change coeff (3+1) d.t = 0
      rw [hu,coeff_succ_X_mul,evenU 3 (by decide)]
    norm_num [ht,evenW 4 (by decide)]

theorem u13_actual_short_jet [TopologicalSpace (W.map (Int.castRingHom ℚ_[p])).Point]
    (_hW : W.Δ ≠ 0) (origin : BernardiOrigin W p) :
    let D := bernardiChartMap (algebraMap ℚ ℚ_[p]) d
    let chart := bernardiAnalyticBuild D
    (∀ n : ℕ, n < 5 → coeff n (D.t + C ((W.b₂ : ℚ_[p]) / 12) * D.w - X) = 0) ∧
    Tendsto (bernardiActualLog W p d) (𝓝 0) (𝓝 0) ∧
    ∀ᶠ A in comap (bernardiActualPoint W p) (𝓝 0), A ≠ 0 →
      let q := bernardiActualLog W p d (bernardiActualPoint W p A)
      let x := bernardiX A + (W.b₂ : ℚ) / 12
      let y := 2 * bernardiY A + (W.a₁ : ℚ) * bernardiX A + W.a₃
      y ≠ 0 ∧ ((-2 * x / y : ℚ) : ℚ_[p]) =
        chart.t q + (W.b₂ : ℚ_[p]) / 12 * chart.w q := by
  intro D chart
  obtain ⟨limit,actual⟩ := bernardi_actual_log W p d origin
  refine ⟨?_,limit,?_⟩
  · intro n hn
    have h := congrArg (algebraMap ℚ ℚ_[p]) (u13_short_jet W d n hn)
    rw [← coeff_map,map_zero] at h
    simpa [D,bernardiChartMap,PowerSeries.map_C,PowerSeries.map_X,
      map_div₀] using h
  filter_upwards [actual] with A h
  intro ha q x y
  obtain ⟨b,hb,ht,hw⟩ := h ha
  change chart.t q * b = -(bernardiX A : ℚ_[p]) at ht
  change chart.w q * b = -1 at hw
  have hby : (y : ℚ_[p]) = 2 * b := by
    rw [hb]
    dsimp only [y]
    push_cast
    ring
  have bn : b ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at hw
    exact neg_ne_zero.mpr one_ne_zero hw.symm
  have yn : (y : ℚ_[p]) ≠ 0 := by rw [hby]; exact mul_ne_zero (by norm_num) bn
  refine ⟨fun h0 => yn (by rw [h0,Rat.cast_zero]),?_⟩
  rw [Rat.cast_div,div_eq_iff yn,hby]
  dsimp only [x]
  push_cast
  linear_combination -2 * ht - ((W.b₂ : ℚ_[p]) / 6) * hw

#print axioms u13_short_jet
#print axioms u13_actual_short_jet
end Q484.Height
