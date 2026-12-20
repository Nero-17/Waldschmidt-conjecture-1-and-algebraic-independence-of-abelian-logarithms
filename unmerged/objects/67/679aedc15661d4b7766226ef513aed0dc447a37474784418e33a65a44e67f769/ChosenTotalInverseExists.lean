import Q484.HeightFull.ChosenTotalUniform
import Q484.HeightFull.ChosenTotalRows
import Q484.SignedFull.DirectPsiInverseEquation
namespace Q484.Signed.Direct
open MvPolynomial Q484.HeightGrid Filter Topology
open scoped Classical
variable {V R : Type} [CommRing R] {d : ℕ} {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
set_option maxHeartbeats 1800000
theorem psiInverse_total_exists (i : V) (Z : PowerSeries (MvPolynomial V R))
    (φ : MvPolynomial V R →+* MvPowerSeries (Fin d) K)
    {a : MvPowerSeries (Fin d) K} {c : K} (hc : φ (X i) = MvPowerSeries.C c)
    (hs : chosenTotalSums (PowerSeries.map φ Z) a)
    {M : ℝ} (hm : 0 < M)
    (h0 : ∀ h, ‖MvPowerSeries.constantCoeff (PowerSeries.coeff h (PowerSeries.map φ Z))‖ ≤ M)
    (hsmall : ‖c‖*M < 1) :
    ∃ b, chosenTotalSums (PowerSeries.map φ (psiInverse i Z)) b := by
  let P := PowerSeries.map φ Z
  have summ (k : Fin d →₀ ℕ) : Summable (fun h => MvPowerSeries.coeff k
      (PowerSeries.coeff h (PowerSeries.map φ (psiInverse i Z)))) := by
    obtain ⟨B,hB,hbound⟩ := hs.uniformPower hm h0 k
    let f := fun ij : ℕ × ℕ => if ij.1 < ij.2 then
      -(c^(ij.1+1) * MvPowerSeries.coeff k (PowerSeries.coeff (ij.2-(ij.1+1)) (P^ij.1))) else 0
    have row (n : ℕ) : Summable (fun j => f (n,j)) := by
      rw [← summable_nat_add_iff (n+1)]
      simpa [f,P,show ∀ j : ℕ, n < j+(n+1) from fun j => by omega] using
        (((hs.pow n k).summable.mul_left (c^(n+1))).neg)
    have hf : Summable f := by
      refine chosenTotalRows f row (fun n => (‖c‖*M)^n*(‖c‖*B)) ?_ ?_
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hsmall).mul_const (‖c‖*B)
      intro n j
      simp only [f]
      split
      · rw [norm_neg,norm_mul,norm_pow]
        refine (mul_le_mul_of_nonneg_left (hbound n _) (by positivity : 0 ≤ ‖c‖^(n+1))).trans ?_
        rw [mul_pow,pow_succ]
        exact le_of_eq (by ring)
      · rw [norm_zero]; positivity
    have hh : Summable (fun ij : ℕ × ℕ => f (ij.2,ij.1)) := (Equiv.prodComm ℕ ℕ).summable_iff.mpr hf
    refine (hh.hasSum.prod_fiberwise ?_).summable
    intro h
    convert hasSum_sum_of_ne_finset_zero (f := fun n => f (n,h)) (s := Finset.range h)
      (fun n hn => if_neg (fun hh => hn (Finset.mem_range.mpr hh))) using 1
    simp only [PowerSeries.coeff_map,psiInverse,PowerSeries.coeff_mk,map_sum,map_neg,map_mul,map_pow φ,hc,
      ← map_pow (MvPowerSeries.C), MvPowerSeries.coeff_C_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [f, if_pos (Finset.mem_range.mp hn),P,← map_pow (PowerSeries.map φ),PowerSeries.coeff_map]
    all_goals first | infer_instance | rfl
  refine ⟨MvPowerSeries.mk (fun k => ∑' h, MvPowerSeries.coeff k
    (PowerSeries.coeff h (PowerSeries.map φ (psiInverse i Z)))), ?_⟩
  intro k
  rw [MvPowerSeries.coeff_mk]
  exact (summ k).hasSum
#print axioms psiInverse_total_exists
end Q484.Signed.Direct
