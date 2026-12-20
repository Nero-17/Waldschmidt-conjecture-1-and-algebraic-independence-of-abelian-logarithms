import Q484.HeightFull.ChosenManyPowerChart
import Q484.HeightFull.ChosenTotalIndex
import Q484.SignedFull.DirectPsiShift
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.CrystalFull MvPolynomial
noncomputable section
variable {I J F K : Type} [Field F] [NormedField K] [CharZero K] {d : ℕ}
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : PsiAxis I → F)
    (u : Fin d → Col I J → K) (z : MarkParam I J → K) (c : I → F)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000

def chosenManyActualMap : MvPolynomial (MarkParam I J) (MvPolynomial (ChosenGenerator I J) F) →+*
    MvPowerSeries (Fin d) K :=
  (aeval (chosenManyPowerChart (σ ∘ x) (σ (n:F)) (σ ∘ g₂) u)).toRingHom.comp
    ((MvPolynomial.map (eval₂Hom σ z)).comp (chosenTotalMap c))

theorem chosenManyActualMap_C (a : F) :
    chosenManyActualMap x σ n g₂ u z c (C (C a)) = MvPowerSeries.C (σ a) := by
  simp [chosenManyActualMap,chosenTotalMap]
  rfl

theorem chosenManyActualMap_X (a : ChosenGenerator I J) :
    chosenManyActualMap x σ n g₂ u z c (C (X a)) =
      chosenManyPowerChart (σ ∘ x) (σ (n:F)) (σ ∘ g₂) u a := by
  simp [chosenManyActualMap,chosenTotalMap]

theorem chosenManyActualMap_log (a : MarkIndex I J) :
    chosenManyActualMap x σ n g₂ u z c (X (.inl a)) = MvPowerSeries.C (z (.inl a)) := by
  simp [chosenManyActualMap,chosenTotalMap,smallCoordinate]
  rfl

theorem chosenManyActualMap_inv (i : I) :
    chosenManyActualMap x σ n g₂ u z c (X (.inr i)) = MvPowerSeries.C (σ (c i)) := by
  simp [chosenManyActualMap,chosenTotalMap,smallCoordinate]
  rfl

#print axioms chosenManyActualMap_X
end
end Q484.Signed.Direct
