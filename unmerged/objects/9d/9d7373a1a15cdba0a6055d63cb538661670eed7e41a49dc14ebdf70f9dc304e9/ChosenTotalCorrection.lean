import Q484.HeightFull.ChosenTotalTorus
import Q484.HeightFull.ChosenTotalExpValue
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
variable {I J F : Type} [Field F] [CharZero F] {d : ℕ}
    {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    (φ : MvPolynomial (MarkParam I J) (MvPolynomial (ChosenGenerator I J) F) →+*
      MvPowerSeries (Fin d) K)
    (g₂ : F) (n₀ : ℕ) (row col : J → I) (j : J)

def chosenHValue (w : Fin 3 → MvPowerSeries (Fin d) K) (l : I) : MvPowerSeries (Fin d) K :=
  fun k => ∑' i : ℕ, MvPowerSeries.coeff k (φ (X (.inl (.inl (l,0)))) ^ (i+1) *
    eval₂Hom (φ.comp (C.comp C)) w (psiHKernel g₂ i))

theorem chosenTotalHValue (W : Fin 3 → ChosenTotalSeries I J (ChosenGenerator I J) F)
    (w : Fin 3 → MvPowerSeries (Fin d) K) (l : I)
    (hw : ∀ s, chosenTotalSums (PowerSeries.map φ (W s)) (w s))
    (bound : ∀ k, ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ i h,
      ‖MvPowerSeries.coeff k (PowerSeries.coeff h (chosenHRow φ g₂ W l i))‖ ≤ b i) :
    chosenTotalSums (PowerSeries.map φ (psiHExponent g₂ W l)) (chosenHValue φ g₂ w l) := by
  have hr (k) (i : ℕ) := (chosenTotalSums.C (φ (X (.inl (.inl (l,0)))) ^ (i+1))).mul
    (chosenTotalSums.eval φ (C.comp C) W w hw (psiHKernel g₂ i)) k
  have hs (k) : Summable (fun ij : ℕ × ℕ => MvPowerSeries.coeff k
      (PowerSeries.coeff ij.2 (chosenHRow φ g₂ W l ij.1))) := by
    obtain ⟨b,hb,h⟩ := bound k
    exact chosenTotalRows _ (fun i => (hr k i).summable) b hb h
  refine chosenTotalH φ g₂ W l w hw _ ?_ hs
  intro k
  exact ((hs k).hasSum.prod_fiberwise (hr k)).summable.hasSum

theorem chosenTotalCorrection (u : PowerSeries F) (sign : Bool)
    (w : Fin 3 → MvPowerSeries (Fin d) K) (v : MvPowerSeries (Fin d) K)
    (hw : ∀ s, chosenTotalSums (PowerSeries.map φ (directPsiShift n₀ g₂ (row j) s)) (w s))
    (bound : ∀ k, ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ i h,
      ‖MvPowerSeries.coeff k (PowerSeries.coeff h (chosenHRow φ g₂ (directPsiShift n₀ g₂ (row j)) (col j) i))‖ ≤ b i)
    (hu : chosenTotalSums (PowerSeries.map φ (psiScalarUnit J (col j) (if sign then u else u⁻¹))) v)
    (hφ : ∀ i : ℕ, φ (C (C ((i.factorial : F)⁻¹))) = MvPowerSeries.C ((i.factorial : K)⁻¹))
    {M r : ℝ} (hm : 0 < M)
    (h0 : ∀ i, ‖MvPowerSeries.constantCoeff (PowerSeries.coeff i
      (PowerSeries.map φ (psiTorusExponent g₂ n₀ (directPsiShift n₀ g₂ (row j)) col j)))‖ ≤ M)
    (hr : 0 ≤ r) (hrm : r*M < 1) (hf : ∀ i : ℕ, ‖((i.factorial : K)⁻¹)‖ ≤ r^i) :
    let a := chosenTorusLinear φ n₀ j + chosenHValue φ g₂ w (col j)
    chosenTotalSums (PowerSeries.map φ (psiCorrection g₂ n₀ row col u j sign))
      (v * chosenTotalExpValue (if sign then a else -a)) := by
  intro a
  rw [psiCorrection,map_mul]
  apply hu.mul
  have hs := chosenTotalHValue φ g₂ _ w (col j) hw bound
  have hp := chosenTotalTorusExponent φ g₂ n₀ _ col j _ hs
  cases sign
  · have hn : chosenTotalSums (PowerSeries.map φ (-psiTorusExponent g₂ n₀
        (directPsiShift n₀ g₂ (row j)) col j)) (-a) := by
      intro k
      simpa only [map_neg] using (hp k).neg
    exact chosenTotalExpValue_sums φ (-psiTorusExponent g₂ n₀ (directPsiShift n₀ g₂ (row j)) col j) (by simp) (-a) hn hφ hm
      (fun i => by simpa only [map_neg,norm_neg] using h0 i) hr hrm hf
  · exact chosenTotalExpValue_sums φ (psiTorusExponent g₂ n₀ (directPsiShift n₀ g₂ (row j)) col j) (by simp) a hp hφ hm h0 hr hrm hf

#print axioms chosenTotalCorrection
end
end Q484.Signed.Direct

