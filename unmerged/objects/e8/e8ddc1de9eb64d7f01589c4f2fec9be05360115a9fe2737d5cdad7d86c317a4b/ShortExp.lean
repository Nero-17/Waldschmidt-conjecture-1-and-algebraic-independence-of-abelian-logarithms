import Q484.HeightFull.ShortDerivative
namespace Q484.Height
open PowerSeries Filter Topology Q484.HeightGrid
variable {F : PowerSeries ℂ} {f : ℂ → ℂ}
set_option maxHeartbeats 1500000

theorem short_exp_unique (F P Q : PowerSeries ℂ) (h : coeff 0 P = coeff 0 Q)
    (p : derivative P = P * F) (q : derivative Q = Q * F) : P = Q := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact h
    | succ n =>
      apply mul_right_cancel₀ (show (n : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
      rw [← coeff_derivative,← coeff_derivative,p,q,coeff_mul,coeff_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      have he : ij.1 + ij.2 = n := by simpa using hij
      rw [ih ij.1 (by omega)]

theorem ShortSeries.exp (h : ShortSeries F f) (h0 : constantCoeff F = 0) :
    ShortSeries (hExpSeries F) (fun q => Complex.exp (f q)) := by
  let E := fun q => Complex.exp (hValue F q)
  let P := PowerSeries.mk (fun n => iteratedDeriv n E 0 / n.factorial)
  have ha := h.analytic.analyticAt
  have ea : AnalyticAt ℂ E 0 := ha.cexp
  have hs : ShortSeries P E := by
    filter_upwards [(hasFPowerSeriesAt_iff.mp ea.hasFPowerSeriesAt).filter_mono nhdsWithin_le_nhds]
      with z hz
    simp only [zero_add,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul] at hz
    have ht : HasSum (fun n => coeff n P * z^n) (E z) := by
      simp only [P,coeff_mk]
      exact hz.congr_fun fun n => mul_comm _ _
    exact ⟨ht.summable.norm,ht.tsum_eq⟩
  have hf : ShortSeries F (hValue F) := h.mono fun _ hx => ⟨hx.1,rfl⟩
  have hd : ∀ᶠ q in 𝓝[≠] (0:ℂ), HasDerivAt (hValue F) (deriv (hValue F) q) q :=
    (ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds).mono fun _ hx =>
      hx.differentiableAt.hasDerivAt
  have hp : derivative P = P * derivative F := by
    exact (hs.deriv_of (g := fun q => E q * deriv (hValue F) q)
      (hd.mono fun _ hx => hx.cexp)).eq (hs.mul (hf.deriv_of hd)) (Eventually.of_forall fun _ => rfl)
  have ho : hValue F 0 = 0 := by
    unfold hValue
    rw [tsum_eq_single 0]
    · simp [coeff_zero_eq_constantCoeff,h0]
    · intro i hi; simp [zero_pow hi]
  have he : hExpSeries F = P := short_exp_unique _ _ _ (by
    rw [coeff_zero_eq_constantCoeff,hExpSeries_constant h0]
    simp [P,E,ho,← coeff_zero_eq_constantCoeff]) (hExpSeries_derivative h0) hp
  rw [he]
  filter_upwards [hs,h] with q hq hfq
  exact ⟨hq.1,hq.2.trans (congrArg Complex.exp hfq.2)⟩

#print axioms ShortSeries.exp
end Q484.Height
