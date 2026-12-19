import Q484.HeightFull.ChosenGridReciprocal
import Q484.HeightFull.ChosenActualCorrection
namespace Q484.Signed.Direct
open scoped Classical
open Q484.HeightGrid Q484.Height Q484.Crystal MvPolynomial
variable {I J F K B : Type} [Field B] [Field F] [CharZero F] [Algebra B F]
    [NontriviallyNormedField K] [CharZero K] {d : ℕ}
    [CompleteSpace K] [IsUltrametricDist K]
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : F)
    (u : Fin d → Col I J → K) (z : MarkParam I J → K) (X₀ : I → B)
    (row col : J → I) (j : J)

theorem chosenBaseInverse (p : ℕ) [hp : Fact p.Prime]
    (hx : (p:ℝ)^12 ≤ ‖σ (algebraMap B F (X₀ (col j)))‖)
    (a : MvPowerSeries (Fin d) K) :
    let c := fun i => (algebraMap B F (X₀ i))⁻¹
    let φ := chosenActualMap x σ n g₂ u z c
    let Z := directPsiShift (J:=J) n g₂ (row j) 1
    chosenTotalSums (PowerSeries.map φ Z) a →
    (∀ h, ‖MvPowerSeries.constantCoeff (PowerSeries.coeff h (PowerSeries.map φ Z))‖ ≤ (p:ℝ)^6) →
    chosenTotalSums (PowerSeries.map φ (psiInverse (.inr (col j)) Z))
      (a - MvPowerSeries.C (σ (algebraMap B F (X₀ (col j)))))⁻¹ := by
  intro c φ Z hs h
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  obtain ⟨hc,hn⟩ := chosenReciprocalSmall p σ _ hx
  have hv := chosenActualInverse x σ n g₂ u z c row col j a
    (by positivity : 0 < (p:ℝ)^6) hc hn hs h
  simpa only [c,map_inv₀,inv_inv] using hv
#print axioms chosenBaseInverse
end Q484.Signed.Direct
