import Q484.HeightFull.ChosenGeneratorField
import Q484.CrystalFull.JetAtPoint
import Q484.SignedFull.DirectFinalJetExpSeries

namespace Q484.HeightGrid
open MvPowerSeries Q484.Crystal Q484.CrystalFull Q484.Signed.Direct
noncomputable section
variable {I J K : Type} [NormedField K] [CharZero K] {d : ℕ}
    (x : ChosenGenerator I J → K) (n g₂ : K) (u : Fin d → Col I J → K)
def chosenPowerEll (i : I ⊕ (Fin 2 ⊕ Fin 2)) :=
  jetAtPoint ![x (.inr (.inl (i,1))),x (.inr (.inl (i,2))),x (.inr (.inl (i,0)))]
    (g₂/2) (fun j a => chosenFactor n i * u j (chosenAxis i a))

def chosenPowerChart : ChosenGenerator I J → MvPowerSeries (Fin d) K
  | .inl _ => C (x (.inl ())) + ∑ j, C (u j .scalar) * X j
  | .inr (.inl (i,r)) => chosenPowerEll x n g₂ u i (![2,0,1] r)
  | .inr (.inr (j,b)) => C (x (.inr (.inr (j,b)))) *
      finalJetExp (fun l => (if b then -n else n) * u l (.center j))

theorem chosenPowerChart_origin (a : ChosenGenerator I J) :
    constantCoeff (chosenPowerChart x n g₂ u a) = x a := by
  rcases a with ⟨⟩ | (⟨i,r⟩|⟨j,b⟩)
  · simp [chosenPowerChart]
  · fin_cases r <;> simp [chosenPowerChart,chosenPowerEll,(jetAtPoint_spec _ _ _).1]
  · simp [chosenPowerChart,← coeff_zero_eq_constantCoeff,finalJetExp_coeff]
#print axioms chosenPowerChart_origin
end
end Q484.HeightGrid
