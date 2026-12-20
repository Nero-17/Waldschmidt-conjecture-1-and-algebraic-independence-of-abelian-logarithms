import Q484.HeightFull.ChosenTotalTriangle
namespace Q484.HeightGrid
open Q484.Signed.Direct MvPowerSeries
variable {d : ℕ} {K V W F : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [Field F] [CharZero F]
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

theorem chosenTotalExp (φ : MvPolynomial V (MvPolynomial W F) →+* MvPowerSeries (Fin d) K)
    (P : PowerSeries (MvPolynomial V (MvPolynomial W F))) (h0 : PowerSeries.constantCoeff P = 0)
    (a b : MvPowerSeries (Fin d) K)
    (hp : chosenTotalSums (PowerSeries.map φ P) a)
    (hφ : ∀ i : ℕ, φ (MvPolynomial.C (MvPolynomial.C ((i.factorial : F)⁻¹))) =
      C ((i.factorial : K)⁻¹))
    (hs : ∀ k, Summable (fun ij : ℕ × ℕ => ((ij.1.factorial : K)⁻¹) *
      coeff k (PowerSeries.coeff ij.2 ((PowerSeries.map φ P)^ij.1))))
    (ha : ∀ k, HasSum (fun i : ℕ => ((i.factorial : K)⁻¹) * coeff k (a^i)) (coeff k b)) :
    chosenTotalSums (PowerSeries.map φ (psiExp P)) b := by
  intro k
  simp only [PowerSeries.coeff_map,psiExp_coeff P h0,map_sum,map_mul,hφ,coeff_C_mul]
  have h := chosenTotalTriangle _ (hs k) (fun i => (hp.pow i k).mul_left _) (ha k)
  simp only [← map_pow,PowerSeries.coeff_map] at h
  apply h
  intro i j hij
  obtain ⟨u,hu⟩ := PowerSeries.X_dvd_iff.mpr h0
  simp [hu,mul_pow,PowerSeries.coeff_X_pow_mul',show ¬ i ≤ j by omega]

#print axioms chosenTotalExp
end Q484.HeightGrid
