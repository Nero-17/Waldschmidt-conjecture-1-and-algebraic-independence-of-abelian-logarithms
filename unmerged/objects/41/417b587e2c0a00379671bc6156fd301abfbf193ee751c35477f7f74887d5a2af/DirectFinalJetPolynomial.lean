import Q484.SignedFull.DirectFinalJetField
import Q484.MixedFull.JetPolynomialCost

namespace Q484.Signed.Direct
open Q484.Crystal Q484.Mixed Q484.Local Q484.Readout Q484.PositiveSection MvPolynomial
noncomputable section
variable {ι I J₀ C₀ F : Type} [Field F] [DecidableEq (Col I J₀)] {n : ℕ}
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀]
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : ι × Fin 3 → F) (f : MvPolynomial (ι × Fin 3) F)

def finalJetPolynomial (k : Fin n → ℕ) : MvPolynomial (FinalParam I J₀ C₀) F :=
  aeval (Sum.elim (MvPolynomial.C ∘ z) MvPolynomial.X)
    (mixedJetPoly (finalJetField curve u₀ n₀ row col χ q₀ label e c)
      (fun _ : Unit => rename Sum.inl f) () k)

end
end Q484.Signed.Direct
