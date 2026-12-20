import Q484.HeightFull.ChosenActualMap
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.CrystalFull MvPolynomial
noncomputable section
variable {I J F K : Type} [Field F] [NormedField K] [CharZero K] {d : ℕ}
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : F)
    (u : Fin d → Col I J → K) (z : MarkParam I J → K) (c : I → F)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
def chosenStartVelocity (i : I) (j : Fin d) (a : Fin 2) :=
  chosenFactor (σ (n:F)) (.inl i) * u j (chosenAxis (.inl i) a)
def chosenShiftVelocity (i : I) (j : Fin d) (a : Fin 2) :=
  σ (n:F) * u j .scalar * z (.inl (.inl (i,a)))
def chosenShiftBase (i : I) (a : Fin 2) :=
  σ (n:F) * σ (x (.inl ())) * z (.inl (.inl (i,a)))

theorem chosenActualTangent (i : I) (j : Fin d) (a : Fin 2) :
    MvPowerSeries.pderiv j (chosenActualMap x σ n g₂ u z c
      (C (C (n:F) * X (.inl ())) * X (.inl (.inl (i,a))))) =
      MvPowerSeries.C (chosenShiftVelocity σ n u z i j a) := by
  rw [map_mul (chosenActualMap x σ n g₂ u z c),map_mul (C : MvPolynomial (ChosenGenerator I J) F →+* MvPolynomial (MarkParam I J) _),map_mul (chosenActualMap x σ n g₂ u z c),chosenActualMap_C,chosenActualMap_X,chosenActualMap_log]
  simp [chosenPowerChart,MvPowerSeries.pderiv_C,MvPowerSeries.pderiv_X,Pi.single_apply,
    Derivation.leibniz,smul_eq_mul,chosenShiftVelocity]
  <;> ring

theorem chosenActualShiftBase (i : I) (a : Fin 2) :
    MvPowerSeries.constantCoeff (chosenActualMap x σ n g₂ u z c
      (C (C (n:F) * X (.inl ())) * X (.inl (.inl (i,a))))) = chosenShiftBase x σ n z i a := by
  rw [map_mul (chosenActualMap x σ n g₂ u z c),map_mul (C : MvPolynomial (ChosenGenerator I J) F →+* MvPolynomial (MarkParam I J) _),map_mul (chosenActualMap x σ n g₂ u z c),chosenActualMap_C,chosenActualMap_X,chosenActualMap_log,
    map_mul,map_mul,chosenPowerChart_origin]
  simp [chosenShiftBase]

theorem chosenActualInitial (i : I) :
    let f := fun r => chosenActualMap x σ n g₂ u z c (C (X (directPsiAxis i r)))
    jetInvariantAt ![f 1,f 2,f 0] (σ g₂/2) (chosenStartVelocity σ n u i) := by
  simp only [chosenActualMap_X]
  have he : ![chosenPowerChart (σ ∘ x) (σ (n:F)) (σ g₂) u (directPsiAxis i 1),
    chosenPowerChart (σ ∘ x) (σ (n:F)) (σ g₂) u (directPsiAxis i 2),
    chosenPowerChart (σ ∘ x) (σ (n:F)) (σ g₂) u (directPsiAxis i 0)] =
    chosenPowerEll (σ ∘ x) (σ (n:F)) (σ g₂) u (.inl i) := by
    funext r
    fin_cases r <;> rfl
  rw [he]
  exact (jetAtPoint_spec _ _ _).2
#print axioms chosenActualTangent
#print axioms chosenActualInitial
end
end Q484.Signed.Direct
