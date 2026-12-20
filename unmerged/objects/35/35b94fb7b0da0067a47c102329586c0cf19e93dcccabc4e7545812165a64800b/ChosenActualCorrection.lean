import Q484.HeightFull.ChosenActualMap
import Q484.HeightFull.ChosenTotalScalarDisk
import Q484.HeightFull.ChosenTotalInverse
import Q484.HeightFull.ChosenTotalCorrection
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.HeightDisk Q484.Crystal MvPolynomial Filter Topology
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [CompleteSpace K] [IsUltrametricDist K]
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : F)
    (u : Fin d → Col I J → K) (z : MarkParam I J → K) (c : I → F)
    (row col : J → I) (j : J)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

theorem chosenActualInverse (a : MvPowerSeries (Fin d) K) {A : ℝ}
    (ha : 0 < A) (hc : ‖σ (c (col j))‖ * A < 1) (hn : σ (c (col j)) ≠ 0) :
    let φ := chosenActualMap x σ n g₂ u z c
    let Z := directPsiShift (J:=J) n g₂ (row j) 1
    chosenTotalSums (PowerSeries.map φ Z) a →
    (∀ h, ‖MvPowerSeries.constantCoeff (PowerSeries.coeff h (PowerSeries.map φ Z))‖ ≤ A) →
    chosenTotalSums (PowerSeries.map φ (psiInverse (.inr (col j)) Z))
      (a - MvPowerSeries.C (σ (c (col j)))⁻¹)⁻¹ := by
  intro φ Z hs h
  exact psiInverse_total _ Z φ (chosenActualMap_inv x σ n g₂ u z c (col j)) hs ha h hc hn

def chosenActualCorrection (S : PowerSeries F) (sign : Bool)
    (w : Fin 3 → MvPowerSeries (Fin d) K) : MvPowerSeries (Fin d) K :=
  let φ := chosenActualMap x σ n g₂ u z c
  let a := chosenTorusLinear φ n j + chosenHValue φ g₂ w (col j)
  MvPowerSeries.C (hValue (PowerSeries.map σ (if sign then S else S⁻¹)) (z (.inl (.inl (col j,0))))) *
    chosenTotalExpValue (if sign then a else -a)

theorem chosenActualCorrection_sums (S : PowerSeries F) (sign : Bool)
    (w : Fin 3 → MvPowerSeries (Fin d) K) {p M r : ℝ} (hp : 2 ≤ p)
    (hq : ‖z (.inl (.inl (col j,0)))‖ ≤ (p^6)⁻¹)
    (hS : UnitBound (p^5) (PowerSeries.map σ (if sign then S else S⁻¹)))
    (hm : 0 < M) (hr : 0 ≤ r) (hrm : r*M < 1)
    (hf : ∀ i : ℕ, ‖((i.factorial : K)⁻¹)‖ ≤ r^i) :
    let φ := chosenActualMap x σ n g₂ u z c
    let W := directPsiShift (J:=J) n g₂ (row j)
    (∀ s, chosenTotalSums (PowerSeries.map φ (W s)) (w s)) →
    (∀ k, ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ i h,
      ‖MvPowerSeries.coeff k (PowerSeries.coeff h (chosenHRow φ g₂ W (col j) i))‖ ≤ b i) →
    (∀ i, ‖MvPowerSeries.constantCoeff (PowerSeries.coeff i
      (PowerSeries.map φ (psiTorusExponent g₂ n W col j)))‖ ≤ M) →
    chosenTotalSums (PowerSeries.map φ (psiCorrection g₂ n row col S j sign))
      (chosenActualCorrection x σ n g₂ u z c col j S sign w) := by
  intro φ W hw bound h0
  have hφ (i : ℕ) : φ (C (C ((i.factorial : F)⁻¹))) = MvPowerSeries.C ((i.factorial : K)⁻¹) := by
    rw [show φ = chosenActualMap x σ n g₂ u z c from rfl,chosenActualMap_C,map_inv₀,map_natCast]
  exact chosenTotalCorrection φ g₂ n row col j S sign w _ hw bound
    (chosenTotalScalarDisk (chosenPowerChart (σ ∘ x) (σ (n:F)) (σ g₂) u)
      σ z c (col j) _ hp hq hS) hφ hm h0 hr hrm hf

#print axioms chosenActualInverse
#print axioms chosenActualCorrection_sums
end
end Q484.Signed.Direct
