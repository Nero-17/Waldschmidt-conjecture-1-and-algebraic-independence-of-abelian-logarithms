import Q484.HeightFull.ChosenTotalFactorial
import Q484.HeightFull.ChosenTotalExp
namespace Q484.HeightGrid
open Q484.Signed.Direct MvPowerSeries
variable {d : ℕ} {K V W F : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [Field F] [CharZero F]
noncomputable def chosenTotalExpValue (a : MvPowerSeries (Fin d) K) :
    MvPowerSeries (Fin d) K :=
  fun k => ∑' i : ℕ, ((i.factorial : K)⁻¹) * coeff k (a^i)
set_option backward.isDefEq.respectTransparency true

theorem chosenTotalExpValue_sums (φ : MvPolynomial V (MvPolynomial W F) →+* MvPowerSeries (Fin d) K)
    (P : PowerSeries (MvPolynomial V (MvPolynomial W F))) (h0 : PowerSeries.constantCoeff P = 0)
    (a : MvPowerSeries (Fin d) K)
    (hp : chosenTotalSums (PowerSeries.map φ P) a)
    (hφ : ∀ i : ℕ, φ (MvPolynomial.C (MvPolynomial.C ((i.factorial : F)⁻¹))) =
      C ((i.factorial : K)⁻¹))
    {M r : ℝ} (hm : 0 < M)
    (hz : ∀ h, ‖constantCoeff (PowerSeries.coeff h (PowerSeries.map φ P))‖ ≤ M)
    (hr : 0 ≤ r) (hrm : r*M < 1) (hf : ∀ i : ℕ, ‖((i.factorial : K)⁻¹)‖ ≤ r^i) :
    chosenTotalSums (PowerSeries.map φ (psiExp P)) (chosenTotalExpValue a) := by
  have hs := hp.factorial hm hz hr hrm hf
  refine chosenTotalExp φ P h0 a _ hp hφ hs ?_
  intro k
  change HasSum _ (∑' i : ℕ, ((i.factorial : K)⁻¹) * coeff k (a^i))
  have hh : HasSum (fun i : ℕ => ((i.factorial : K)⁻¹) * coeff k (a^i)) _ :=
    (hs k).hasSum.prod_fiberwise (fun i => (hp.pow i k).mul_left ((i.factorial : K)⁻¹))
  exact hh.summable.hasSum
#print axioms chosenTotalExpValue_sums
end Q484.HeightGrid
