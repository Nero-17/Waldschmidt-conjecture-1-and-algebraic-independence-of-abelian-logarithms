import Q484.HeightFull.ChosenTotalInverseExists
import Q484.HeightFull.ChosenTotalRows
import Q484.SignedFull.DirectPsiInverseEquation
namespace Q484.Signed.Direct
open MvPolynomial Q484.HeightGrid Filter Topology
open scoped Classical
variable {V R : Type} [CommRing R] {d : ℕ} {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
set_option maxHeartbeats 1800000
theorem psiInverse_total (i : V) (Z : PowerSeries (MvPolynomial V R))
    (φ : MvPolynomial V R →+* MvPowerSeries (Fin d) K)
    {a : MvPowerSeries (Fin d) K} {c : K} (hc : φ (X i) = MvPowerSeries.C c)
    (hs : chosenTotalSums (PowerSeries.map φ Z) a)
    {M : ℝ} (hm : 0 < M)
    (h0 : ∀ h, ‖MvPowerSeries.constantCoeff (PowerSeries.coeff h (PowerSeries.map φ Z))‖ ≤ M)
    (hsmall : ‖c‖*M < 1) (hc0 : c ≠ 0) :
    chosenTotalSums (PowerSeries.map φ (psiInverse i Z)) (a - MvPowerSeries.C (c⁻¹))⁻¹ := by
  obtain ⟨b,hb⟩ := psiInverse_total_exists i Z φ hc hs hm h0 hsmall
  let T : PowerSeries (MvPolynomial V R) := PowerSeries.C (X i) * PowerSeries.X
  have hT : chosenTotalSums (PowerSeries.map φ T) (MvPowerSeries.C c) := by
    unfold T
    rw [map_mul,PowerSeries.map_C,hc,PowerSeries.map_X]
    conv_rhs => rw [← mul_one (MvPowerSeries.C c : MvPowerSeries (Fin d) K)]
    apply (chosenTotalSums.C _).mul
    intro k
    simpa using hasSum_single (f := fun h => MvPowerSeries.coeff k
      (PowerSeries.coeff h (PowerSeries.X : PowerSeries (MvPowerSeries (Fin d) K)))) 1
      (fun n hn => by simp [PowerSeries.coeff_X,hn])
  have he : PowerSeries.map φ (psiInverse i Z) *
      (PowerSeries.map φ T * PowerSeries.map φ Z + PowerSeries.C (-1)) = PowerSeries.map φ T := by
    have t := congrArg (PowerSeries.map φ) (psiInverse_equation i Z)
    simpa only [T,map_mul,map_add,map_one,map_neg,sub_eq_add_neg] using t
  have h := hb.mul ((hT.mul hs).add (chosenTotalSums.C (-1)))
  rw [he] at h
  have eq : b * (MvPowerSeries.C c * a + -1) = MvPowerSeries.C c := by
    ext k
    exact (h k).unique (hT k)
  have inv : (MvPowerSeries.C c : MvPowerSeries (Fin d) K) * MvPowerSeries.C (c⁻¹) = 1 := by
    rw [← map_mul,mul_inv_cancel₀ hc0,map_one]
  have prod : (a - MvPowerSeries.C (c⁻¹)) * b = 1 := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one inv)
    rw [← mul_assoc,mul_sub,inv,mul_one,mul_comm _ b,sub_eq_add_neg,eq]
  have hn := left_ne_zero_of_mul_eq_one (show MvPowerSeries.constantCoeff (a - MvPowerSeries.C (c⁻¹)) *
    MvPowerSeries.constantCoeff b = 1 by rw [← map_mul,prod,map_one])
  have hv := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one prod)
    (prod.trans (MvPowerSeries.mul_inv_cancel _ hn).symm)
  rw [← hv]
  exact hb
#print axioms psiInverse_total
end Q484.Signed.Direct
