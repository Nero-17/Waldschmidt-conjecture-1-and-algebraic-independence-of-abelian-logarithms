import Q484.HeightFull.ChosenTotalIndex
import Q484.HeightFull.ChosenPsiEval

namespace Q484.HeightGrid
open Q484.Mixed Q484.Crystal MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
variable {F K A I J : Type} [Field F] [Field K] [Fintype A] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    [Nonempty (MarkParam I J)]
    (e : Fin d ≃ Col I J) (row col : J → I)
    (W : Col I J → A → MvPolynomial A F) (x : A → F)

theorem chosenTotalExtract (P : ChosenTotalSeries I J A F)
    (hp : ∀ h, (PowerSeries.coeff h P).IsHomogeneous h)
    (c : I → F) (k : Fin d → ℕ) (φ : F →+* K) (z : MarkParam I J → K) (h : ℕ) :
    let ψ := eval₂Hom φ z
    ψ ((chosenPsiSeries e row col W x (chosenTotalTerms P) (chosenTotalCoeff P)
      chosenTotalIndex k).layer c h) =
      chosenJetLinear
        (fun i j => ∑ t, C (shearMatrix row col z t (e i)) * MvPolynomial.map φ (W t j))
        (φ ∘ x) k (MvPolynomial.map ψ (chosenTotalMap c (PowerSeries.coeff h P))) := by
  have aux (n : ℕ) := chosenPsiCut_apply e row col W x (chosenTotalTerms P)
    (chosenTotalCoeff P) chosenTotalIndex c n k φ z
  simp only [chosenTotalCut P hp,jetCut,map_sum] at aux
  cases h with
  | zero => simpa only [zero_add,Finset.sum_range_one] using aux 0
  | succ h =>
    have hs := aux (h+1)
    rw [Finset.sum_range_succ _ (h+1),Finset.sum_range_succ _ (h+1),aux h] at hs
    exact add_left_cancel hs

#print axioms chosenTotalExtract
end
end Q484.HeightGrid
