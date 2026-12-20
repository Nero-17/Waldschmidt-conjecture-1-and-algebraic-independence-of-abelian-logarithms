import Q484.HeightFull.ChosenLayerEval
import Q484.HeightFull.ChosenTotalCorrection
import Q484.SignedFull.DirectPsiHDegree
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial Filter Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency true
variable {I J F : Type} [Field F] [CharZero F] {d : ℕ}
    {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    (φ : MvPolynomial (MarkParam I J) (MvPolynomial (ChosenGenerator I J) F) →+*
      MvPowerSeries (Fin d) K)
    (σ : F →+* K)
    (g₂ : F) (n₀ : ℕ) (W : Fin 3 → ChosenTotalSeries I J (ChosenGenerator I J) F)
    (col : J → I) (j : J)

theorem chosenTotalHBounds (w : Fin 3 → MvPowerSeries (Fin d) K)
    (hw : ∀ s, chosenTotalSums (PowerSeries.map φ (W s)) (w s))
    (q : K) (hq : φ (X (.inl (.inl (col j,0)))) = MvPowerSeries.C q)
    (hφ : ∀ a, φ (C (C a)) = MvPowerSeries.C (σ a))
    {A D M : ℝ} (ha : 1 ≤ A) (hd : 1 ≤ D) (hm : 0 < M) (hml : M < 1)
    (hc : ∀ i m, ‖σ ((psiHKernel g₂ i).coeff m)‖ ≤ D^(i+1))
    (hW : ∀ s h, ‖MvPowerSeries.constantCoeff (PowerSeries.coeff h (PowerSeries.map φ (W s)))‖ ≤ A)
    (hsmall : ‖q‖*D*A^2 ≤ M) (hl : ‖MvPowerSeries.constantCoeff (chosenTorusLinear φ n₀ j)‖ ≤ M) :
    (∀ k, ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ i h,
      ‖MvPowerSeries.coeff k (PowerSeries.coeff h (chosenHRow φ g₂ W (col j) i))‖ ≤ b i) ∧
    (∀ i, ‖MvPowerSeries.constantCoeff (PowerSeries.coeff i
      (PowerSeries.map φ (psiTorusExponent g₂ n₀ W col j)))‖ ≤ M) := by
  have ha0 := zero_lt_one.trans_le ha
  have hd0 := zero_lt_one.trans_le hd
  have row (k : Fin d →₀ ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ i,
      ChosenLayerBound k (M^(i+1)) B (chosenHRow φ g₂ W (col j) i) := by
    obtain ⟨B,hB,h⟩ := chosenUniformLayers _ w hw ha0 hW k
    have hb := zero_le_one.trans hB
    refine ⟨B,hB,?_⟩
    intro i
    have he := chosenLayerEval φ σ (C.comp C) W (psiHKernel g₂ i) hφ h ha hb
      (by positivity : 0 ≤ D^(i+1)) _ (psiHKernel_degree g₂ i) (hc i)
    rw [chosenHRow,hq,← map_pow MvPowerSeries.C]
    have hq' := chosenLayerC (k:=k) (q^(i+1)) (le_of_eq (norm_pow q (i+1))) hb
    intro l hl' n
    refine (hq'.mul he (by positivity) (by positivity) hb l hl' n).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [pow_mul,← mul_pow,← mul_pow,← mul_assoc]
    exact pow_le_pow_left₀ (by positivity) hsmall _
  constructor
  · intro k
    obtain ⟨B,hB,h⟩ := row k
    refine ⟨fun i => M^(i+1)*B^k.degree,?_,fun i l => h i k ⟨0,add_zero _⟩ l⟩
    simpa only [pow_succ,zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hm.le hml).mul_const M).mul_const (B^k.degree)
  · intro i
    rw [psiTorusExponent,map_add,map_add,map_add]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    refine max_le ?_ ?_
    · rw [map_mul,PowerSeries.map_C,PowerSeries.map_X,PowerSeries.coeff_C_mul,PowerSeries.coeff_X]
      split
      · rw [mul_one]; exact hl
      · rw [mul_zero,map_zero,norm_zero]; exact hm.le
    · obtain ⟨B,hB,h⟩ := row 0
      rw [PowerSeries.coeff_map,psiHExponent,PowerSeries.coeff_mk,map_sum,map_sum]
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hm.le
      intro t _
      have ht := h t 0 ⟨0,add_zero _⟩ (i-(t+1))
      rw [chosenHRow,PowerSeries.coeff_C_mul,PowerSeries.coeff_map,
        MvPowerSeries.coeff_zero_eq_constantCoeff,map_zero,pow_zero,mul_one] at ht
      rw [map_mul,map_pow]
      exact ht.trans (pow_le_of_le_one hm.le hml.le (by omega))

#print axioms chosenTotalHBounds
end
end Q484.Signed.Direct
