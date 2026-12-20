import Q484.SignedFull.DirectPsiRawEndpoint
import Q484.SignedFull.DirectPsiRawManyPhysical
namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull Q484.HeightGrid MvPolynomial
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : PsiAxis I → F)
    (z : MarkParam I J → K) (c t : I → F)
    (row col : J → I) (S : I → PowerSeries F) (y : I → Fin 3 → K) (e : Fin d ≃ Col I J)
set_option maxHeartbeats 1800000

open Q484.Readout Q484.Height.MarkedProjection
variable [CompleteSpace K] [IsUltrametricDist K]
    (u : I → Fin 3 → F) (ρ : J → Bool → F)

theorem rawPsiManyPoint_eval
    (hu : ∀ i r, y i r = σ (u i r))
    (hρ : ∀ j s, MvPowerSeries.constantCoeff (chosenTorusEnd x σ n (g₂ (.inl (row j))) z row col (S (row j)) y e j s) =
      σ (ρ j s)) (j : PsiGenerator I J) :
    MvPowerSeries.constantCoeff (chosenManyPhysicalGenerators x σ n g₂ z c row col S y e j) =
      σ (rawPsiPoint x c row col u ρ j) := by
  rcases j with (_ | (⟨a,r⟩ | ⟨j,s⟩)) | j
  · simp [chosenManyPhysicalGenerators,rawPsiPoint]
  · cases a with
    | inl i => simp [chosenManyPhysicalGenerators,chosenPhysicalMoving,rawPsiPoint,
        (jetAtPoint_spec _ _ _).1,hu]
    | inr i => fin_cases r <;> simp [chosenManyPhysicalGenerators,rawPsiPoint,(jetAtPoint_spec _ _ _).1]
  · exact hρ j s
  · simp [chosenManyPhysicalGenerators,chosenPhysicalMoving,rawPsiPoint,
      MvPowerSeries.constantCoeff_inv,(jetAtPoint_spec _ _ _).1,hu]

variable [Fintype I] {L : PsiAxis I → Type} (axis : Sigma L ≃ J)

def rawPsiManyCoord (j : Unit × P L) (k : Fin d → ℕ) :=
  algebraicJet (fun i q => ∑ b, rawPsiManyField n g₂ t row col e i b * pderiv b q)
    (eval (rawPsiPoint x c row col u ρ)) (psiChartPoly axis (X j)) k

theorem rawPsiManyCoord_eval
    (hu : ∀ i r, y i r = σ (u i r))
    (hρ : ∀ j s, MvPowerSeries.constantCoeff (chosenTorusEnd x σ n (g₂ (.inl (row j))) z row col (S (row j)) y e j s) =
      σ (ρ j s))
    (hne : ∀ j, y (row j) 0 ≠ (σ (c (col j)))⁻¹)
    (ht : ∀ j s i,
      let w := chosenPhysicalMoving σ n (g₂ (.inl (row j))) y e (row j)
      let v := chosenPhysicalTangent (σ (n:F)) (Pi.single (e i) 1)
      let L := (w 2-MvPowerSeries.C (σ (t (col j)))) *
        (w 1-MvPowerSeries.C (σ (c (col j)))⁻¹)⁻¹ * MvPowerSeries.C (2:K)⁻¹
      let D := MvPowerSeries.C (v (.center j)) + L*MvPowerSeries.C (v (.log (row j) 0))
      MvPowerSeries.pderiv i (chosenTorusEnd x σ n (g₂ (.inl (row j))) z row col (S (row j)) y e j s) =
        chosenTorusEnd x σ n (g₂ (.inl (row j))) z row col (S (row j)) y e j s * (if s then D else -D))
    (j : Unit × P L) (k : Fin d → ℕ) :
    σ (rawPsiManyCoord x n g₂ c t row col e u ρ axis j k) =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
        (chosenChartCoordinates axis (chosenManyPhysicalGenerators x σ n g₂ z c row col S y e) j) := by
  unfold rawPsiManyCoord
  rw [directRawJet_eval σ _ _ _ (rawPsiManyPoint_eval x σ n g₂ z c row col S y e u ρ hu hρ)
    (rawPsiManyField_eval x σ n g₂ z c t row col S y e hne ht),chosenChartCoordinates_eval]
  simp
#print axioms rawPsiManyCoord_eval
end
end Q484.Signed.Direct

