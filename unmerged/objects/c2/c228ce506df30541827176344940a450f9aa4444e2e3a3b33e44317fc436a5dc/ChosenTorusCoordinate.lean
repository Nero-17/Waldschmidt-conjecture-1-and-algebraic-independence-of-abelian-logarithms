import Q484.HeightFull.ChosenTorusPair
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

theorem chosenTorusCoordinate (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {X₀ Y₀ B₀ : ℕ → K} (jet : HJet X₀ Y₀ B₀ (σ g₂))
    (hx : y (row j) 0 = X₀ 0) (hy : y (row j) 1 = Y₀ 0) (hb : y (row j) 2 = B₀ 0)
    (hX : ∀ m, ‖X₀ m‖ ≤ ((p:ℝ)^3)^(m+1)) (hB : ‖B₀ 0‖ ≤ (p:ℝ)^3)
    (hs : UnitBound ((p:ℝ)^3) (PowerSeries.map σ S))
    (hq : ‖z (.inl (.inl (col j,0)))‖ ≤ ((p:ℝ)^6)⁻¹)
    (hg : ‖σ (n:F) * σ (x (.inl ())) * z (.inl (.inr j))‖ ≤ ((p:ℝ)^2)⁻¹)
    (hρ : x (.inr (.inr (j,true))) * x (.inr (.inr (j,false))) = 1) (sign : Bool) :
    let value : K :=
      σ (x (.inr (.inr (j,true)))) *
        NormedSpace.exp (σ (n:F) * σ (x (.inl ())) * z (.inl (.inr j))) *
        hValue (PowerSeries.map σ S * hExpSeries (hJetKernel X₀ (B₀ 0))) (z (.inl (.inl (col j,0))))
    constantCoeff (chosenTorusEnd x σ n g₂ z row col S y e j sign) = if sign then value else value⁻¹ := by
  intro value
  have h1 : constantCoeff (chosenPhysicalCenterLog x σ n z row col e j) =
      σ (n:F) * σ (x (.inl ())) * z (.inl (.inr j)) := by simp [chosenPhysicalCenterLog]
  have h2 := chosenHOrigin σ g₂ z (chosenPhysicalMoving σ n g₂ y e (row j)) (col j) jet
    (by simpa [chosenPhysicalMoving,(jetAtPoint_spec _ _ _).1] using hx)
    (by simpa [chosenPhysicalMoving,(jetAtPoint_spec _ _ _).1] using hy)
    (by simpa [chosenPhysicalMoving,(jetAtPoint_spec _ _ _).1] using hb)
  have hh := chosen_hJet_bound p X₀ (B₀ 0) hX hB _ hq
  have ha : ‖constantCoeff (chosenPhysicalCenterLog x σ n z row col e j +
      chosenPhysicalH σ g₂ z (chosenPhysicalMoving σ n g₂ y e (row j)) (col j))‖ ≤ ((p:ℝ)^2)⁻¹ := by
    rw [map_add,h1,h2]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hg hh)
  have h := chosenTorusOrigin x σ n g₂ z row col S y e j p jet hx hy hb hX hB hs hq hg hh
  cases sign
  · have hi := congrArg (constantCoeff (σ:=Fin d) (R:=K))
      (chosenTorusPair x σ n g₂ z row col S y e j p hρ hs hq ha)
    rw [map_mul,map_one,h,mul_comm] at hi
    exact eq_inv_of_mul_eq_one_left hi
  · exact h

#print axioms chosenTorusCoordinate
end
end Q484.Signed.Direct
