import Q484.HeightFull.ChosenSignedCorrectedIdeal

namespace Q484.JointCrystal
open Q484.HeightGrid Q484.Smooth MvPolynomial NumberField
variable {F U V X Λ : Type} [Field F] [NumberField F]
    (idx : U → V) (translate : MvPolynomial U F →+* MvPolynomial U F)
    (s : Finset Λ) {D E L : Ideal (𝓞 F)}

theorem signed_sum_ideal (P : Λ → MvPolynomial U F)
    (hp : ∀ l ∈ s, gridIdealClear D (rename idx (translate (P l)))) :
    gridIdealClear D (rename idx (translate (∑ l ∈ s, P l))) := by
  rw [map_sum, map_sum]
  exact gridIdealClear.sum _ _ _ hp

theorem signed_sum_corrected_ideal [Fintype X]
    (P : Λ → X → X → MvPolynomial U F) (right lift : Matrix X X F)
    (hp : ∀ l ∈ s, ∀ i j, gridIdealClear D (rename idx (translate (P l i j))))
    (hr : ∀ i j, IdealClears E (right i j))
    (hl : ∀ i j, IdealClears L (lift i j))
    (i j : X) :
    let raw : Matrix X X (MvPolynomial U F) := fun a b => translate (∑ l ∈ s, P l a b)
    gridIdealClear (D*E*L) (rename idx
      ((raw * right.map (C : F →+* MvPolynomial U F) +
        lift.map (C : F →+* MvPolynomial U F)) i j)) := by
  intro raw
  exact signed_pair_corrected_ideal idx raw right lift
    (fun a b => signed_sum_ideal idx translate s (fun l => P l a b) (fun l h => hp l h a b)) hr hl i j

#print axioms signed_sum_corrected_ideal
end Q484.JointCrystal
