import Q484.HeightFull.BernardiSigma
import Q484.Signed.CMReceivingField
import Q484.Height.BernardiChartQ
import Q484.Height.BernardiCoordinates
namespace Q484.Height
open PowerSeries Q484.Signed Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

private theorem rankSeriesDerivative {z a : K} {f : PowerSeries K}
    (hz : z ≠ 0) (h : SeriesValue z f a) :
    SeriesValue z (derivative f) (∑' n : ℕ, coeff n (derivative f) * z^n) := by
  have hs := ((summable_nat_add_iff 1).mpr h.2).mul_right ‖z‖⁻¹
  have hsum : Summable (fun n : ℕ => ‖coeff n (derivative f) * z^n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hs
    intro n
    rw [coeff_derivative,← Nat.cast_succ,norm_mul,norm_mul,norm_mul,pow_succ,norm_mul,
      mul_assoc ‖coeff (n+1) f‖,mul_assoc ‖z^n‖,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),mul_one]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K _)) (norm_nonneg _)
  exact ⟨hsum.of_norm.hasSum,hsum⟩

theorem rankChiShift (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {E : WeierstrassCurve K} {R : PowerSeries K} (chart : SigmaFormalChart E R)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (c : K) (hc : E.a₂ / 3 = c) :
    ∀ᶠ z : K in 𝓝 0, z ≠ 0 →
      bernardiSum (R+C c) z ≠ 0 ∧
      cmZeta E R z =
        (∑' n : ℕ, coeff n (derivative (bernardiSeries (R+C c))) * z^n) / bernardiSum (R+C c) z := by
  have even := (chart.bounds p h1 h3).1
  have even' : sigmaEven (R + C c) := by
    intro i hi
    have hn : i ≠ 0 := by obtain ⟨j,hj⟩ := hi; omega
    simp [even i hi, coeff_C, hn, Ne.symm hn]
  have neg := bernardi_shift even' (-c)
  rw [map_neg,add_neg_cancel_right] at neg
  have small : ∀ᶠ z : K in 𝓝 0, (p : ℝ) * ‖-c*z^2/2‖ < 1/2 :=
    (show Continuous (fun z : K => (p : ℝ) * ‖-c*z^2/2‖) by fun_prop).continuousAt
      |>.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [bernardi_disc_values p chart h1 h3,small,
    bernardi_shift_on_disc p chart h1 h3 c] with z h hz hv hn
  obtain ⟨hs,ha,_⟩ := h hn
  have he : SeriesValue z (sigmaExp (-c)) (NormedSpace.exp (-c*z^2/2)) := by
    have habs := (sigmaExp_radius p (-c) z hz).1
    refine ⟨?_,habs⟩
    rw [← sigmaExp_tsum]
    exact habs.of_norm.hasSum
  have hf := (he.mul ha).1.tsum_eq
  rw [← neg] at hf
  have hx : SeriesValue z X z := by simpa using SeriesValue.X_pow z 1
  have hd := (((((SeriesValue.const z (-c)).mul hx).mul he).mul ha).add
    (he.mul (rankSeriesDerivative hn ha))).1.tsum_eq
  have hder : derivative (bernardiSeries (R+C c)) =
      C (-c) * X * sigmaExp (-c) * bernardiSeries R +
      sigmaExp (-c) * derivative (bernardiSeries R) := by
    rw [neg,Derivation.leibniz,sigmaExp_derivative]
    simp only [smul_eq_mul]
    ring
  rw [← hder] at hd
  have nz := (hv hn).1
  refine ⟨nz,?_⟩
  rw [cmZeta,hc,hd,eq_div_iff nz]
  change bernardiSum (R+C c) z = _ at hf
  rw [hf]
  field_simp
  <;> ring
#print axioms rankChiShift
end Q484.Height
