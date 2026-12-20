import Q484.HeightFull.ChosenActualTangent
import Q484.HeightFull.ChosenShiftTotal
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull MvPolynomial
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [CompleteSpace K] [IsUltrametricDist K]
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : F)
    (u : Fin d → Col I J → K) (z : MarkParam I J → K) (c : I → F)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1300000

def chosenActualVelocity (i : I) :=
  chosenStartVelocity σ n u i + chosenShiftVelocity σ n u z i

def chosenActualMoving (y : I → Fin 3 → K) (i : I) (r : Fin 3) :=
  jetAtPoint (y i) (σ g₂ / 2) (chosenActualVelocity σ n u z i) (![2,0,1] r)

theorem chosenActualMove (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (i : I) (X₀ Y₀ b : ℕ → K) (jet : HJet X₀ Y₀ b (σ g₂))
    (hx : ‖X₀ 0‖ ≤ (p:ℝ)^3) (hy : ‖Y₀ 0‖ ≤ ((p:ℝ)^3)^2)
    (hb : ‖b 0‖ ≤ (p:ℝ)^3) (hg : ‖σ g₂ / 2‖ ≤ ((p:ℝ)^3)^3)
    (hz : ∀ a, ‖chosenShiftBase x σ n z i a‖ ≤ ((p:ℝ)^6)⁻¹)
    (hstart : ∀ r, σ (x (directPsiAxis i r)) = ![b 0,X₀ 0,Y₀ 0] r)
    (y : I → Fin 3 → K)
    (hend : y i = let t := chosenShiftBase x σ n z i
      ![jetShift X₀ (t 0) 0,jetShift Y₀ (t 0) 0,jetShiftB b (t 0) (t 1) 0])
    (r : Fin 3) :
    chosenTotalSums (PowerSeries.map (chosenActualMap x σ n g₂ u z c) (directPsiShift n g₂ i r))
      (chosenActualMoving σ n g₂ u z y i r) := by
  let φ := chosenActualMap x σ n g₂ u z c
  let U := chosenActualVelocity σ n u z
  let ψ := chosenActualEnd (J:=J) σ g₂ y U
  have he : chosenShiftXYZ ψ i = jetAtPoint (y i) (σ g₂ / 2) (U i) := by
    unfold chosenShiftXYZ ψ
    simp only [chosenActualEnd_axis]
    funext l
    fin_cases l <;> rfl
  have ht (a) : MvPowerSeries.constantCoeff (chosenShiftArg φ n i a) =
      chosenShiftBase x σ n z i a := chosenActualShiftBase x σ n g₂ u z c i a
  change chosenTotalSums _ (jetAtPoint (y i) (σ g₂ / 2) (U i) (![2,0,1] r))
  rw [← chosenActualEnd_axis (J:=J)]
  refine chosenShiftTotal p φ ψ σ n g₂ i (chosenStartVelocity σ n u i)
    (chosenShiftVelocity σ n u z i) (chosenActualMap_C x σ n g₂ u z c)
    (fun a => by simp [ψ,chosenActualEnd]) (chosenActualInitial x σ n g₂ u z c i)
    ?_ (fun a j => chosenActualTangent x σ n g₂ u z c i j a)
    X₀ Y₀ b jet hx hy hb hg ?_ ?_ ?_ r
  · rw [he]
    exact (jetAtPoint_spec _ _ _).2
  · intro a
    rw [ht]
    exact hz a
  · intro l
    fin_cases l <;> simp [chosenShiftXYZ,φ,chosenActualMap_X,chosenPowerChart_origin,hstart]
  · intro l
    rw [he,(jetAtPoint_spec _ _ _).1,hend]
    simp only [ht]
#print axioms chosenActualMove
end
end Q484.Signed.Direct
