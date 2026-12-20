import Q484.SignedFull.DirectPsiInverse
import Q484.HeightFull.ChosenTotalIndex
import Q484.HeightGrid.HValue

namespace Q484.Signed.Direct
open MvPolynomial Q484.HeightGrid
noncomputable section
variable {V R F I J A K : Type} [CommRing R] [Field F] [NormedField K] [IsUltrametricDist K]

theorem psiInverse_chosenCut [Nonempty (MarkParam I J)] (i : I)
    (Z : ChosenTotalSeries I J A F) (hz : ∀ h, (PowerSeries.coeff h Z).IsHomogeneous h)
    (c : I → F) (cut : ℕ) :
    let P := psiInverse (.inr i) Z
    chosenPsiCut (chosenTotalTerms P) (chosenTotalCoeff P) chosenTotalIndex c cut =
      ∑ h ∈ Finset.range (cut+1), chosenTotalMap c (PowerSeries.coeff h
        (∑ n ∈ Finset.range cut,
          -(PowerSeries.C ((X (.inr i))^(n+1)) * (PowerSeries.X^(n+1) * Z^n)))) := by
  intro P
  rw [chosenTotalCut P (psiInverse_homogeneous _ Z hz)]
  refine Finset.sum_congr rfl fun h hh => ?_
  exact congrArg (chosenTotalMap c) (psiInverse_cut _ _ _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hh)))

#print axioms psiInverse_chosenCut

end
end Q484.Signed.Direct

