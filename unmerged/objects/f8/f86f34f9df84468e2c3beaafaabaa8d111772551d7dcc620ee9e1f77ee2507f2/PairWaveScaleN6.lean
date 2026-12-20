import Q484.SingleCrystal.StreamPrincipalCard
import Q484.SingleCrystal.StreamHalfScale
import Q484.HeightGrid.TestCount
import Q484.Scales.CoordinateSize
namespace Q484.SingleCrystal
open NumberField IsDedekindDomain Q484.Scales Filter Module
open scoped Classical
set_option synthInstance.maxSize 8192
theorem pairWaveScaleN6 {seq D : ℕ → ℕ} (paper : PaperScale seq D) {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 0 < k) (e L₀ w : ℕ) :
    ∀ᶠ i : ℕ in atTop,
    let m := seq i
    (m:ℝ) ≤ precision a m (D i) / 2 ∧
    ∀ (rows len d₀ : ℕ),
    let n := (auxU k m)^100 * ((rows*len+2)*(k*(3*2^k)*d₀))+1
    ∀ {K F L P : Type} [Field K] [NumberField K] [Field F] [NumberField F]
      [Field L] [NumberField L] [Algebra K F] [Algebra L F] [FiniteDimensional L F]
      [Algebra L ℂ] [Fintype P] [DecidableEq P]
      (place : Ideal (𝓞 K)) [place.IsMaximal],
      finrank ℚ F ≤ m^e → n ≤ m^L₀ → Fintype.card P ≤ w →
      Nonempty (↥(primesOverFinset place (𝓞 F)) × (P → Fin n) × (F →ₐ[L] ℂ)) ∧
      Fintype.card (F →ₐ[ℚ] ℂ) ≤ m^e ∧ Fintype.card (F →ₐ[L] ℂ) ≤ m^e ∧
      (primesOverFinset place (𝓞 F)).card ≤ m^e ∧
      Fintype.card (↥(primesOverFinset place (𝓞 F)) × (P → Fin n) × (F →ₐ[L] ℂ)) ≤
        2^((auxU k m)^2) := by
  filter_upwards [paper.m_top.eventually (streamPrincipalCard hk e L₀ w),
    paper.absorb k 2 0 0 (show 0 < 2*a by positivity)] with i card h
  intro m
  constructor
  · simp only [Real.rpow_zero, mul_one] at h
    rw [precision, le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  · intro rows len d₀ n K F L P _ _ _ _ _ _ _ _ _ _ _ _ place _ hF hN hw
    exact card (F:=F) (L:=L) (P:=P) place n hF (Nat.succ_pos _) hN hw

#print axioms pairWaveScaleN6
end Q484.SingleCrystal
