import Q484.HeightFull.ChosenTotalChart
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
variable {I J F : Type} [Field F] [CharZero F] {d : ℕ}
    {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    (φ : MvPolynomial (MarkParam I J) (MvPolynomial (ChosenGenerator I J) F) →+*
      MvPowerSeries (Fin d) K)
    (g₂ : F) (W : Fin 3 → ChosenTotalSeries I J (ChosenGenerator I J) F) (j : I)

def chosenHRow (i : ℕ) :=
  PowerSeries.C (φ (X (.inl (.inl (j,0)))) ^ (i+1)) *
    PowerSeries.map φ (eval₂Hom ((PowerSeries.C.comp C).comp C) W (psiHKernel g₂ i))

theorem chosenTotalH (w : Fin 3 → MvPowerSeries (Fin d) K)
    (hw : ∀ s, chosenTotalSums (PowerSeries.map φ (W s)) (w s))
    (a : MvPowerSeries (Fin d) K)
    (ha : ∀ k, HasSum (fun i : ℕ => MvPowerSeries.coeff k
      (φ (X (.inl (.inl (j,0)))) ^ (i+1) *
        eval₂Hom (φ.comp (C.comp C)) w (psiHKernel g₂ i))) (MvPowerSeries.coeff k a))
    (hs : ∀ k, Summable (fun ij : ℕ × ℕ => MvPowerSeries.coeff k
      (PowerSeries.coeff ij.2 (chosenHRow φ g₂ W j ij.1)))) :
    chosenTotalSums (PowerSeries.map φ (psiHExponent g₂ W j)) a := by
  intro k
  have hr (i : ℕ) := (chosenTotalSums.C (φ (X (.inl (.inl (j,0)))) ^ (i+1))).mul
    (chosenTotalSums.eval φ (C.comp C) W w hw (psiHKernel g₂ i)) k
  have h := chosenTotalDiagonal _ (hs k) hr (ha k)
  rw [← hasSum_nat_add_iff' 1]
  simp only [PowerSeries.coeff_map]
  simp only [Finset.range_one,Finset.sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff,
    psiHExponent_zero,map_zero,sub_zero,zero_add]
  convert h using 1
  funext n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i l => MvPowerSeries.coeff k
    (PowerSeries.coeff l (chosenHRow φ g₂ W j i)))]
  simp only [PowerSeries.coeff_map,psiHExponent,PowerSeries.coeff_mk,map_sum,map_mul,map_pow,
    Nat.add_sub_add_right,chosenHRow,PowerSeries.coeff_C_mul]
  apply Finset.sum_congr rfl
  intro b hb
  rw [← map_pow PowerSeries.C,PowerSeries.coeff_C_mul,PowerSeries.coeff_map]

#print axioms chosenTotalH
end
end Q484.Signed.Direct





