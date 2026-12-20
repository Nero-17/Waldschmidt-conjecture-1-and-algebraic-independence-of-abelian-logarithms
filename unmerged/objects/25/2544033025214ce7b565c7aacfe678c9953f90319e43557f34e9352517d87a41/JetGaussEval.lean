import Q484.CrystalFull.JetGauss

namespace Q484.CrystalFull
open MvPowerSeries

variable {σ I K : Type*} [NormedField K] [IsUltrametricDist K]

theorem JetRadius.eval {r : JetRadius σ} (P : MvPolynomial I K)
    (g : I → MvPowerSeries σ K) {M H : ℝ} (hH : 1 ≤ H)
    (hc : ∀ i, ‖P.coeff i‖ ≤ M) (hg : ∀ i, r.Bound (g i) H) :
    r.Bound (MvPolynomial.eval₂ C g P) (M * H ^ P.totalDegree) := by
  classical
  have hm := (norm_nonneg _).trans (hc 0)
  have hh := zero_le_one.trans hH
  intro d
  change ‖coeff d (MvPolynomial.eval₂Hom C g P)‖ * r.weight d ≤ _
  conv_lhs => rw [P.as_sum]
  rw [map_sum,map_sum]
  apply jet_sum_weight _ _ (r.nonnegative _) (by positivity)
  intro m h
  have hb := JetRadius.prod (r := r) m.support (fun i => g i ^ m i)
    (fun i => H ^ m i) (fun i _ => (hg i).pow (m i))
  rw [Finset.prod_pow_eq_pow_sum] at hb
  have hterm := ((r.constant (P.coeff m)).mul hb) d
  rw [MvPolynomial.eval₂Hom_monomial]
  exact hterm.trans (mul_le_mul (hc m) (pow_le_pow_right₀ hH (MvPolynomial.le_totalDegree h))
    (by positivity) hm)

end Q484.CrystalFull


