import Q484.HeightFull.ChosenTotalScalar
import Q484.HeightDisk.DiskValue
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.HeightDisk Q484.Crystal MvPolynomial
open scoped Classical
variable {I J F : Type} [Field F] {d : ℕ} {K : Type} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
set_option backward.isDefEq.respectTransparency true

theorem chosenTotalScalarDisk (b : ChosenGenerator I J → MvPowerSeries (Fin d) K)
    (σ : F →+* K) (z : MarkParam I J → K) (c : I → F)
    (j : I) (u : PowerSeries F) {p : ℝ} (hp : 2 ≤ p)
    (hq : ‖z (.inl (.inl (j,0)))‖ ≤ (p^6)⁻¹)
    (hu : UnitBound (p^5) (PowerSeries.map σ u)) :
    chosenTotalSums (PowerSeries.map ((aeval b).toRingHom.comp
      ((MvPolynomial.map (eval₂Hom σ z)).comp (chosenTotalMap c))) (psiScalarUnit J j u))
      (MvPowerSeries.C (hValue (PowerSeries.map σ u) (z (.inl (.inl (j,0))))) : MvPowerSeries (Fin d) K) := by
  obtain ⟨d₁,_⟩ := hu.disk hp le_rfl
  obtain ⟨a,ha,_⟩ := d₁ _ hq
  refine chosenTotalScalar _ σ j u (z (.inl (.inl (j,0)))) _ ?_ ?_ ha.summable.hasSum
  · simp [chosenTotalMap,smallCoordinate]
    rfl
  · intro a
    simp [chosenTotalMap]
    rfl
#print axioms chosenTotalScalarDisk
end Q484.Signed.Direct
