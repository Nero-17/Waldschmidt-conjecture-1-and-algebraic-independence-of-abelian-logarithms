import Q484.SignedFull.LowerSiteWeight
namespace Q484.HeightGrid
variable {F L V N X Y : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
  [Fintype N] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
open Q484.Criterion Q484.Readout Q484.Tensor Q484.Spectral
theorem SitePaths.chosenPost (imag : L) (hi : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)] {places : Finset V} {t m : ℕ} {weight weight' : ℝ}
    {model : V → N → (F →ₐ[L] ℂ) → X → Y → ℂ}
    {value : (((Fin t → X) × (Fin t → Y)) → ℝ) → ℝ}
    {base overhead β : ℝ} (paths : Nonempty (SitePaths places t m weight model value base overhead β))
    (hw : weight' ≤ weight)
    (lift : V → N → F)
    (valid : ∀ v ∈ places, ∀ i, ∀ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
      ‖τ (lift v i)‖ ≤ weight') :
    ∃ (support : ((Fin t → X) × (Fin t → Y)) → Finset ℤ)
      (coeff : ((Fin t → X) × (Fin t → Y)) → ℤ → ℤ)
      (rounded : ((Fin t → X) × (Fin t → Y)) → ℝ),
      rounded = (fun i => dyadicTrunc (support i) (coeff i) m) ∧
      ‖(∑ v ∈ places, ∑ i, ∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
        τ (lift v i) • sampleTensorFrob slotCoord t
          (fun l k => pairedCoordinates (model v i) τ (l,k))) - traceVector rounded‖ ≤ β ∧
      Nonempty (ModelData ((Fin t → X) × (Fin t → Y)) rounded (value rounded) base overhead) := by
  obtain ⟨p⟩ := SitePaths.lowerWeight paths hw
  obtain ⟨net⟩ := p.network lift valid
  exact net.select imag hi
end Q484.HeightGrid
