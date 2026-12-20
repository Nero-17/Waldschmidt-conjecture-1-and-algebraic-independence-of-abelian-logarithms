import Q484.HeightFull.ChosenIdealClear

namespace Q484.HeightGrid
open Q484.Smooth Q484.Local NumberField MvPolynomial
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor
variable {F V Y S Places I J : Type} [Field F] [NumberField F] [Fintype Y]

theorem chosen_ideal_odd (row col : J → I) (scale : ℕ) (idx : V → Option (MarkIndex I J))
    (raw : S → Matrix Y Y F) (U : Matrix Y Y F)
    (repl : Places → S → Matrix Y Y (MvPolynomial V F))
    {H : ℝ}
    (env : jointEnvelope (fun z => (∃ u i j, (raw u * U) i j = z) ∨
      ∃ v u i j m₀, (repl v u i j).coeff m₀ = z) H) :
    ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ normalizedLogNorm D ≤ H ∧
      (∀ v u i j, gridIdealClear D (((repl v u).map (chartSubstitution row col scale idx)) i j)) ∧
      (∀ u i j, IdealClears D ((raw u * U) i j)) := by
  obtain ⟨D,hd,hn,clear⟩ := jointEnvelope.ideal env
  refine ⟨D,hd,hn,?_,fun u i j => clear _ (.inl ⟨u,i,j,rfl⟩)⟩
  intro v u i j
  rw [Matrix.map_apply]
  exact gridIdealClear.chart row col scale idx
    (fun m => clear _ (.inr ⟨v,u,i,j,m,rfl⟩))

#print axioms chosen_ideal_odd
end Q484.HeightGrid
