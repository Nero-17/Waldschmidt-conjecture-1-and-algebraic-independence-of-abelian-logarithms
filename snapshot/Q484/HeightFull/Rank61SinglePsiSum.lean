import Q484.HeightFull.Rank61SingleGroupJet
import Q484.HeightFull.ChosenPsiJet
namespace Q484.HeightGrid
open Q484.Readout Q484.Height Q484.Crystal MvPolynomial
open scoped Classical
set_option maxHeartbeats 1800000

theorem rank61SinglePsiSum {I J A T F : Type} [Field F] [Infinite F] [Fintype A]
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    {d D : ℕ} (f : Fin D ≃ Col I J) (e : Fin d ≃ SingleCol I J)
    (row col : J → I) (W : Col I J → A → MvPolynomial A F)
    (point : A → F) (terms : ℕ → Finset T) (q : ℕ → T → MvPolynomial A F)
    (index : ∀ h, T → Fin h → MarkParam I J) (c : I → F) (cut : ℕ) (k : Fin d → ℕ) :
    let π := e.symm ∘ collapseCol ∘ f
    rank61SingleSymbolic f e row col W point (chosenPsiCut terms q index c cut) k =
      ∑ l ∈ rank61Labels D (∑ i, k i) with rank61Push π l = k,
        jetCut ((chosenPsiSeries f row col W point terms q index l).layer c) cut := by
  intro π
  refine (rank61SingleGroupJet π (chosenMarkedField f row col W)
    (chosenPsiCut terms q index c cut) (C ∘ point) k).trans ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  apply MvPolynomial.funext
  intro z
  have he : eval₂Hom (RingHom.id F) z = eval z := by ext <;> simp
  have h := chosenPsiJet_eval f row col W point terms q index c cut l (RingHom.id F) z
  dsimp only at h
  rw [he] at h
  exact h.symm

#print axioms rank61SinglePsiSum
end Q484.HeightGrid