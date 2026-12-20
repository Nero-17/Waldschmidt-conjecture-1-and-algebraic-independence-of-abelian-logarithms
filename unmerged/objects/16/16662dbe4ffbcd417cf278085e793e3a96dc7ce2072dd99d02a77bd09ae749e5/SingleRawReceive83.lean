import Q484.SignedFull.DirectPsiChartSeries
import Q484.HeightFull.ChosenGeneratorField
import Q484.SignedFull.SingleLetterRecv83

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Readout Q484.Local Q484.Height Q484.Crystal MvPolynomial
open Q484.CrystalFull Q484.Height.MarkedProjection
open scoped Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

theorem singleRawReceive83 {D d N : ℕ} {I J F K S : Type} [Field F] [CharZero F]
    [NormedField K] [IsUltrametricDist K] [Fintype I] [Nonempty (MarkParam I J)]
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (idx : Fin D ≃ Col I J) (e : Fin d ≃ SingleCol I J)
    (row col : J → I) (n : ℕ) (g₂ : F) (c t : I → F)
    {L : PsiAxis I → Type} (axis : Sigma L ≃ J) (letter : S → MvPolynomial (Unit × P L) F)
    (series : PowerSeries F) (cut : ℕ)
    (ok : (Fin D → ZMod N) → Prop) [DecidablePred ok]
    (base : (Fin D → ZMod N) → ChosenGenerator I J → F)
    (u : (Fin D → ZMod N) → I → Fin 3 → F) (ρ : (Fin D → ZMod N) → J → Bool → F)
    (σ : F →+* K) (x : MarkParam I J → K) (prec recv : ℝ) (order : ℕ)
    (shift : Equiv.Perm (Fin d → ZMod N)) :
    let π := e.symm ∘ collapseCol ∘ idx
    let raw := fun z => rawPsiPoint (base z) c row col (u z) (ρ z)
    let pt := fun y : Fin d → ZMod N => if ok (y ∘ π) then raw (y ∘ π) else 0
    let W := rank61SingleFields π (rawPsiField n g₂ t row col idx)
    let field := chosenGeneratorField (I:=I) (J:=J) (n:F) g₂
    ∀ (s : S) (y : Fin d → ZMod N), ok (y ∘ π) →
    let z := y ∘ π
    let point := base (shift y ∘ π)
    let gen := rawPsiCoord (base z) n g₂ c t row col idx (u z) (ρ z) axis
    let T := psiChartSeries g₂ n row col series axis (letter s)
    let poly := fun l => jetCut ((chosenPsiSeries idx row col field point
      (chosenTotalTerms T) (chosenTotalCoeff T) chosenTotalIndex l).layer c) cut
    (∀ l, (∑ i, l i) ≤ order →
      ‖σ (letterCoeff (letter s) gen l) - eval x (MvPolynomial.map σ (poly l))‖ ≤ (2:ℝ)^(-40*prec) ∧
      ‖σ (letterCoeff (letter s) gen l)‖ ≤ (2:ℝ)^recv) →
    let single := fun j => algebraicJet (fun i => hjetField W i) (eval (pt y))
      ((psiChartVar axis j).elim 1 X)
    let q := chosenPsiCut (chosenTotalTerms T) (chosenTotalCoeff T) chosenTotalIndex c cut
    ∀ k, (∑ i, k i) ≤ order →
      ‖σ (letterCoeff (letter s) single k) - eval x (MvPolynomial.map σ
        (rank61SingleSymbolic idx e row col field point q k))‖ ≤
        (2:ℝ)^(-40*prec) ∧ ‖σ (letterCoeff (letter s) single k)‖ ≤ (2:ℝ)^recv := by
  intro π raw pt W field s y hy z point gen T poly h single q
  refine singleLetterRecv83 idx e row col field point (chosenTotalTerms T) (chosenTotalCoeff T)
    chosenTotalIndex c cut (rawPsiField n g₂ t row col idx) (pt y)
    (fun j => (psiChartVar axis j).elim 1 X) (letter s) σ x prec recv order ?_
  have eq : (fun j => algebraicJet (fun i => hjetField (rawPsiField n g₂ t row col idx) i)
      (eval (pt y)) ((psiChartVar axis j).elim 1 X)) = gen := by
    have hp : pt y = raw z := if_pos hy
    rw [hp]
    funext j
    exact (rawPsiCoord_flow (base z) n g₂ c t row col idx (u z) (ρ z) axis j).symm
  dsimp only
  rw [eq]
  exact h
#print axioms singleRawReceive83
end Q484.Signed.Direct
