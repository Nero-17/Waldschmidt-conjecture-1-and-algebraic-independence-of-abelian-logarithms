import Q484.HeightFull.RankArchTorusJetPair

namespace Q484.Signed.Direct
open Q484.Height Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
set_option maxHeartbeats 1800000

theorem chosenTowerLocalMove {I F B K : Type} [Field F] [NontriviallyNormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) (E : WeierstrassCurve K) [E.IsElliptic] (W Z : PowerSeries K)
    (σ : F →+* K) (g : F) (coordinates : B → Fin 3 → F) (T : I → B)
    (shift : I → Fin 2 → K) (u : I → Fin 3 → F)
    (V Y : I → E.toAffine.Point)
    (hz : ∀ i, ‖shift i 0‖ ≤ ((p:ℝ)^6)⁻¹)
    (move : ∀ i, Y i = V i + longGroupPoint E W Z (shift i 0))
    (hx : ∀ i, σ (u i 0) = affineCoords E.toAffine (Y i) false + E.b₂/12)
    (hy : ∀ i, σ (u i 1) = 2*affineCoords E.toAffine (Y i) true +
      E.a₁*affineCoords E.toAffine (Y i) false + E.a₃)
    (hb : ∀ i, σ (u i 2) = σ (coordinates (T i) 0) + shift i 1 - longL E W Z (shift i 0) -
      longDiskSlope E (V i) (longGroupPoint E W Z (shift i 0))) :
    let x := fun i => σ (coordinates (T i) 1)
    let y := fun i => σ (coordinates (T i) 2)
    let b := fun i => σ (coordinates (T i) 0)
    let X₀ := fun i => initialX (x i) (y i) (b i) (σ g)
    let Y₀ := fun i => initialY (x i) (y i) (b i) (σ g)
    let B₀ := fun i => initialB (x i) (y i) (b i) (σ g)
    (∀ i (r v : K), ‖r‖ ≤ ((p:ℝ)^6)⁻¹ →
      let P := V i + longGroupPoint E W Z r
      jetShift (X₀ i) r 0 = affineCoords E.toAffine P false + E.b₂/12 ∧
      jetShift (Y₀ i) r 0 = 2*affineCoords E.toAffine P true +
        E.a₁*affineCoords E.toAffine P false + E.a₃ ∧
      jetShiftB (B₀ i) r v 0 =
        b i + v - longL E W Z r - longDiskSlope E (V i) (longGroupPoint E W Z r)) →
    ∀ i (j : Fin 3), ![jetShift (X₀ i) (shift i 0) 0,jetShift (Y₀ i) (shift i 0) 0,
      jetShiftB (B₀ i) (shift i 0) (shift i 1) 0] j = σ (u i j) := by
  intro x y b X₀ Y₀ B₀ law i j
  obtain ⟨ex,ey,eb⟩ := law i (shift i 0) (shift i 1) (hz i)
  have ex' := hx i
  have ey' := hy i
  rw [move i] at ex' ey'
  fin_cases j
  · exact ex.trans ex'.symm
  · exact ey.trans ey'.symm
  · exact eb.trans (hb i).symm

#print axioms chosenTowerLocalMove
end Q484.Signed.Direct
