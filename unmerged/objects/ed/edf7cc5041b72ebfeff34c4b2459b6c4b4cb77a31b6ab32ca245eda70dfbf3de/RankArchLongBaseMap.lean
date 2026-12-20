import Q484.HeightGrid.HValue
import Q484.HeightFull.TwistExponential
namespace Q484.Height
open Q484.HeightGrid PowerSeries NormedSpace
variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
  [NormedAlgebra ℚ_[p] K] [CharZero K] [CompleteSpace K]

theorem rankArchHValueMap (P : PowerSeries ℚ_[p]) (x : ℚ_[p])
    (hs : Summable (fun n : ℕ => P.coeff n * x^n)) :
    algebraMap ℚ_[p] K (hValue P x) =
      hValue (PowerSeries.map (algebraMap ℚ_[p] K) P) (algebraMap ℚ_[p] K x) := by
  have h := hs.hasSum.map (algebraMap ℚ_[p] K) (continuous_algebraMap ℚ_[p] K)
  unfold hValue
  simpa only [Function.comp_def, map_mul,map_pow,PowerSeries.coeff_map] using h.tsum_eq.symm

theorem rankArchLongBaseMap {F : Type} [Field F] (σ : F →+* K)
    (coord s c : F) (smallS Θ z q t gamma : ℚ_[p]) (rad : ℝ)
    (hg : ‖gamma‖ < rad) (ht : ‖-(t*q)‖ ≤ twistRadius p)
    (hmem : gamma ∈ Metric.eball (0 : ℚ_[p]) (expSeries ℚ_[p] ℚ_[p]).radius)
    (hcoord : coord = s*c) (hs : σ s = algebraMap ℚ_[p] K smallS)
    (P : PowerSeries ℚ_[p])
    (hΘ : Θ = ((z+q)*hValue P (z+q))/(z*hValue P z*(q*hValue P q)))
    (sum : ∀ x, x = z ∨ x = q ∨ x = z+q → Summable (fun n : ℕ => P.coeff n * x^n))
    (base : σ coord / algebraMap ℚ_[p] K (smallS*Θ*exp (-(t*q))) =
      algebraMap ℚ_[p] K (exp gamma)) :
    let f := algebraMap ℚ_[p] K
    let S := PowerSeries.map f P
    ‖f gamma‖ < rad ∧ σ (s*c) / (σ s * ((f z+f q)*hValue S (f z+f q)) /
      (f z*hValue S (f z)*(f q*hValue S (f q))) * exp (-f t*f q)) = exp (f gamma) := by
  intro f S
  refine ⟨by simpa only [f,norm_algebraMap'] using hg,?_⟩
  rw [hcoord,hΘ, map_mul (algebraMap ℚ_[p] K), map_mul (algebraMap ℚ_[p] K), map_div₀, map_mul (algebraMap ℚ_[p] K), map_mul (algebraMap ℚ_[p] K), map_mul (algebraMap ℚ_[p] K), map_mul (algebraMap ℚ_[p] K),
    rankArchHValueMap P _ (sum _ (.inr (.inr rfl))), rankArchHValueMap P _ (sum _ (.inl rfl)),
    rankArchHValueMap P _ (sum _ (.inr (.inl rfl))), map_add,
    algebraMap_exp_comm_of_mem_ball _ (twist_exp_mem _ ht),
    algebraMap_exp_comm_of_mem_ball _ hmem,map_neg,map_mul (algebraMap ℚ_[p] K),← neg_mul,← mul_div_assoc] at base
  rw [hs]
  exact base
#print axioms rankArchLongBaseMap
end Q484.Height


