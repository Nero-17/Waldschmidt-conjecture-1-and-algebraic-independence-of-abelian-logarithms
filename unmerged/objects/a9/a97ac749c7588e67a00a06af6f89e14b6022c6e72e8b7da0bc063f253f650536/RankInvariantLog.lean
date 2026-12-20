import Q484.Height.BernardiAnalyticBuild

namespace Q484.Height
open Filter Topology Q484.Signed

/-- A germ over a characteristic zero field is determined by its differential
and value at the centre. No connectedness of the ball is required. -/
theorem rankAnalyticZero {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [CharZero K] (f : K → K) (hf : AnalyticAt K f 0) (hz : f 0 = 0)
    (hd : ∀ᶠ x in 𝓝 0, HasDerivAt f 0 x) : ∀ᶠ x in 𝓝 0, f x = 0 := by
  obtain ⟨p,r,h⟩ := hf
  have he : fderiv K f =ᶠ[𝓝 0] 0 := by
    filter_upwards [hd] with x hx
    ext y
    simp [hx.hasFDerivAt.fderiv]
  have hp := h.fderiv.hasFPowerSeriesAt.congr he
  have hzero (n : ℕ) (x : K) : p n (fun _ => x) = 0 := by
    cases n with
    | zero => exact (h.coeff_zero _).trans hz
    | succ n =>
      have hh := p.derivSeries_apply_diag n x
      rw [hp.apply_eq_zero n x,ContinuousLinearMap.zero_apply,nsmul_eq_mul] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)
  filter_upwards [h.eventually_hasSum] with x hx
  simpa only [zero_add,hzero,tsum_zero] using hx.tsum_eq.symm

theorem rankInvariantLogOfDerivative {p : ℕ} [Fact p.Prime]
    {E : WeierstrassCurve ℚ_[p]} {P : PowerSeries ℚ_[p]}
    (d : SigmaFormalChart E P) (L : ℚ_[p] → ℚ_[p]) (hl : AnalyticAt ℚ_[p] L 0)
    (hz : L 0 = 0) :
    let a := bernardiAnalyticBuild d
    (∀ᶠ x in 𝓝 0, deriv L (a.t x) * deriv a.t x = 1) →
      ∀ᶠ x in 𝓝 0, L (a.t x) = x := by
  intro a hd
  have ha : AnalyticAt ℚ_[p] a.t 0 := (d.inverse p).1
  have hc : AnalyticAt ℚ_[p] L (a.t 0) := by rwa [a.zero_t]
  have h : AnalyticAt ℚ_[p] (fun x => L (a.t x) - x) 0 :=
    (hc.comp ha).sub (analyticAt_id)
  refine (rankAnalyticZero _ h (by simp [a.zero_t,hz]) ?_).mono fun _ hx => sub_eq_zero.mp hx
  filter_upwards [hd,ha.eventually_analyticAt,ha.continuousAt.eventually hc.eventually_analyticAt]
    with x hx hax hlx
  have hh := (hlx.differentiableAt.hasDerivAt.comp x
    hax.differentiableAt.hasDerivAt).sub (hasDerivAt_id' x)
  rw [hx,sub_self] at hh
  exact hh

end Q484.Height

#print axioms Q484.Height.rankInvariantLogOfDerivative
