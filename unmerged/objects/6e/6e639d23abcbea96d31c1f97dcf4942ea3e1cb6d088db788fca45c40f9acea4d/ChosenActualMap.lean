import Q484.HeightFull.ChosenPowerChart
import Q484.HeightFull.ChosenTotalIndex
import Q484.SignedFull.DirectPsiShift
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.CrystalFull MvPolynomial
noncomputable section
variable {I J F K : Type} [Field F] [NormedField K] [CharZero K] {d : ℕ}
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : F)
    (u : Fin d → Col I J → K) (z : MarkParam I J → K) (c : I → F)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000

def chosenActualMap : MvPolynomial (MarkParam I J) (MvPolynomial (ChosenGenerator I J) F) →+*
    MvPowerSeries (Fin d) K :=
  (aeval (chosenPowerChart (σ ∘ x) (σ (n:F)) (σ g₂) u)).toRingHom.comp
    ((MvPolynomial.map (eval₂Hom σ z)).comp (chosenTotalMap c))

theorem chosenActualMap_C (a : F) :
    chosenActualMap x σ n g₂ u z c (C (C a)) = MvPowerSeries.C (σ a) := by
  simp [chosenActualMap,chosenTotalMap]
  rfl

theorem chosenActualMap_X (a : ChosenGenerator I J) :
    chosenActualMap x σ n g₂ u z c (C (X a)) =
      chosenPowerChart (σ ∘ x) (σ (n:F)) (σ g₂) u a := by
  simp [chosenActualMap,chosenTotalMap]

theorem chosenActualMap_log (a : MarkIndex I J) :
    chosenActualMap x σ n g₂ u z c (X (.inl a)) = MvPowerSeries.C (z (.inl a)) := by
  simp [chosenActualMap,chosenTotalMap,smallCoordinate]
  rfl

theorem chosenActualMap_inv (i : I) :
    chosenActualMap x σ n g₂ u z c (X (.inr i)) = MvPowerSeries.C (σ (c i)) := by
  simp [chosenActualMap,chosenTotalMap,smallCoordinate]
  rfl

def chosenActualEndValue (y : I → Fin 3 → K) (U : I → Fin d → Fin 2 → K) :
    ChosenGenerator I J → MvPowerSeries (Fin d) K
  | .inr (.inl (.inl i,r)) => jetAtPoint (y i) (σ g₂ / 2) (U i) (![2,0,1] r)
  | _ => 0

def chosenActualEnd (y : I → Fin 3 → K) (U : I → Fin d → Fin 2 → K) :
    MvPolynomial (ChosenGenerator I J) F →+* MvPowerSeries (Fin d) K :=
  eval₂Hom (MvPowerSeries.C.comp σ) (chosenActualEndValue σ g₂ y U)

theorem chosenActualEnd_axis (y : I → Fin 3 → K) (U : I → Fin d → Fin 2 → K)
    (i : I) (r : Fin 3) :
    chosenActualEnd (J:=J) σ g₂ y U (X (directPsiAxis i r)) =
      jetAtPoint (y i) (σ g₂ / 2) (U i) (![2,0,1] r) := by
  simp [chosenActualEnd,directPsiAxis,chosenActualEndValue]
#print axioms chosenActualMap_X
#print axioms chosenActualEnd_axis
end
end Q484.Signed.Direct
