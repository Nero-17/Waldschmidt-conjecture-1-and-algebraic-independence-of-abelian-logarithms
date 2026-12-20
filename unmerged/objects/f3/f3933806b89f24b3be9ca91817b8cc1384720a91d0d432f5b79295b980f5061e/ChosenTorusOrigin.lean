import Q484.HeightFull.ChosenHOrigin
import Q484.HeightFull.ChosenExpOrigin
import Q484.HeightFull.TranslatedHValue
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull MvPowerSeries
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    [CompleteSpace K] [IsUltrametricDist K]
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : F)
    (z : MarkParam I J → K) (row col : J → I) (S : PowerSeries F)
    (y : I → Fin 3 → K) (e : Fin d ≃ Col I J) (j : J)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1600000

theorem chosenTorusOrigin (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {X₀ Y₀ B₀ : ℕ → K} (jet : HJet X₀ Y₀ B₀ (σ g₂))
    (hx : y (row j) 0 = X₀ 0) (hy : y (row j) 1 = Y₀ 0) (hb : y (row j) 2 = B₀ 0)
    (hX : ∀ m, ‖X₀ m‖ ≤ ((p:ℝ)^3)^(m+1)) (hB : ‖B₀ 0‖ ≤ (p:ℝ)^3)
    (hs : UnitBound ((p:ℝ)^3) (PowerSeries.map σ S))
    (hq : ‖z (.inl (.inl (col j,0)))‖ ≤ ((p:ℝ)^6)⁻¹)
    (hg : ‖σ (n:F) * σ (x (.inl ())) * z (.inl (.inr j))‖ ≤ ((p:ℝ)^2)⁻¹)
    (hh : ‖hValue (hJetKernel X₀ (B₀ 0)) (z (.inl (.inl (col j,0))))‖ ≤ ((p:ℝ)^2)⁻¹) :
    constantCoeff (chosenTorusEnd x σ n g₂ z row col S y e j true) =
      σ (x (.inr (.inr (j,true)))) *
        NormedSpace.exp (σ (n:F) * σ (x (.inl ())) * z (.inl (.inr j))) *
        hValue (PowerSeries.map σ S * hExpSeries (hJetKernel X₀ (B₀ 0))) (z (.inl (.inl (col j,0)))) := by
  have h1 : constantCoeff (chosenPhysicalCenterLog x σ n z row col e j) =
      σ (n:F) * σ (x (.inl ())) * z (.inl (.inr j)) := by simp [chosenPhysicalCenterLog]
  have h2 := chosenHOrigin σ g₂ z (chosenPhysicalMoving σ n g₂ y e (row j)) (col j) jet
    (by simpa [chosenPhysicalMoving,(jetAtPoint_spec _ _ _).1] using hx)
    (by simpa [chosenPhysicalMoving,(jetAtPoint_spec _ _ _).1] using hy)
    (by simpa [chosenPhysicalMoving,(jetAtPoint_spec _ _ _).1] using hb)
  simp only [chosenTorusEnd,if_true,map_mul,constantCoeff_C]
  rw [chosenExpOriginAdd p _ _ (by rw [h1]; exact hg) (by rw [h2]; exact hh),h1,h2,
    jet_hValue_exp p X₀ (B₀ 0) _ hX hB hs _ hq]
  ring
#print axioms chosenTorusOrigin
end
end Q484.Signed.Direct
