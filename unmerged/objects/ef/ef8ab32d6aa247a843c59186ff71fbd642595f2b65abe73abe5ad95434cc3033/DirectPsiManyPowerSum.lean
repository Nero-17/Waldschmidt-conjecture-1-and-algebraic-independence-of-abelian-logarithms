import Q484.HeightFull.ChosenTotalPowerSum
import Q484.HeightFull.ChosenManyPowerChart
namespace Q484.HeightGrid
open Q484.Signed.Direct Q484.Crystal MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {I J F K : Type} [Field F] [NormedField K] [CharZero K] {d : ℕ}
    [Fintype I] [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    [Nonempty (MarkParam I J)]

theorem chosenManyPowerSum (e : Fin d ≃ Col I J) (row col : J → I)
    (n : F) (g₂ : PsiAxis I → F) (x : ChosenGenerator I J → F)
    (P : ChosenTotalSeries I J (ChosenGenerator I J) F)
    (hp : ∀ h, (PowerSeries.coeff h P).IsHomogeneous h)
    (c : I → F) (k : Fin d → ℕ) (φ : F →+* K) (z : MarkParam I J → K)
    (a : MvPowerSeries (Fin d) K) :
    let b := chosenManyPowerChart (φ ∘ x) (φ n) (φ ∘ g₂) (fun i t => shearMatrix row col z t (e i))
    chosenTotalSums (PowerSeries.map ((aeval b).toRingHom.comp
      ((MvPolynomial.map (eval₂Hom φ z)).comp (chosenTotalMap c))) P) a →
    HasSum (fun h => eval₂Hom φ z ((chosenPsiSeries e row col (chosenManyGeneratorField n g₂)
      x (chosenTotalTerms P) (chosenTotalCoeff P) chosenTotalIndex k).layer c h))
      (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k) a) := by
  intro b hs
  exact chosenTotalPowerSum e row col (chosenManyGeneratorField n g₂) x P hp c k φ z b
    (chosenManyPowerChart_origin _ _ _ _) (chosenManyPowerODE φ (φ ∘ x) n g₂ _) a hs
#print axioms chosenManyPowerSum
end
end Q484.HeightGrid

