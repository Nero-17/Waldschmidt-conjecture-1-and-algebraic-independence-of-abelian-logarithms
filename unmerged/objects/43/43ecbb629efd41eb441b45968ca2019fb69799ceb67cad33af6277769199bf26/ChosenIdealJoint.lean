import Q484.HeightFull.ChosenIdealClear

namespace Q484.HeightGrid
open Q484.Smooth Q484.Local Q484.Mixed NumberField MvPolynomial
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor
variable {F V X S U I J : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]

theorem joint_chart_ideal (row col : J → I) (scale : ℕ) (idx : V → Option (MarkIndex I J))
    (raw : S → Matrix X X (MvPolynomial V F)) (π : U → Equiv.Perm X)
    (corr : Matrix X X F) (lift : U → S → Matrix X X F)
    {family : F → Prop} {H : ℝ} (env : jointEnvelope family H)
    (hraw : ∀ s i j m, family ((raw s i j).coeff m))
    {E L : Ideal (𝓞 F)}
    (hc : ∀ i j, IdealClears E (corr i j))
    (hl : ∀ u s i j, IdealClears L (lift u s i j)) :
    ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ normalizedLogNorm D ≤ H ∧
      ∀ u s i j, gridIdealClear (D*E*L)
        (chartSubstitution row col scale idx (rightGrid (π u) (raw s) corr (lift u s) i j)) := by
  obtain ⟨D,hd,hn,clear⟩ := jointEnvelope.ideal env
  refine ⟨D,hd,hn,fun u s i j => gridIdealClear.chart row col scale idx ?_⟩
  exact gridIdealClear.rightGrid (π u) (raw s) corr (lift u s)
    (fun x y m => clear _ (hraw s x y m)) hc (hl u s) i j

#print axioms joint_chart_ideal
end Q484.HeightGrid
