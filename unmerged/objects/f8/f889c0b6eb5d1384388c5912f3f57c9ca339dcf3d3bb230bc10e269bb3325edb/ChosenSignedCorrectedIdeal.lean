import Q484.HeightFull.ChosenIdealWord

namespace Q484.JointCrystal
open Q484.HeightGrid Q484.Smooth MvPolynomial NumberField

theorem signed_pair_corrected_ideal {F U V X : Type} [Field F] [NumberField F]
    [Fintype X] (idx : U → V) (P : Matrix X X (MvPolynomial U F))
    (right lift : Matrix X X F) {D E L : Ideal (𝓞 F)}
    (hp : ∀ i j, gridIdealClear D (rename idx (P i j)))
    (hr : ∀ i j, IdealClears E (right i j))
    (hl : ∀ i j, IdealClears L (lift i j))
    (i j : X) : gridIdealClear (D*E*L) (rename idx
      ((P * right.map (C : F →+* MvPolynomial U F) +
        lift.map (C : F →+* MvPolynomial U F)) i j)) := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, map_add, map_sum, map_mul, rename_C]
  refine gridIdealClear.add (gridIdealClear.restrict (D:=D*E) ?_ Ideal.mul_le_left)
    ((gridIdealClear.of_scalar (hl i j)).restrict Ideal.mul_le_right)
  exact gridIdealClear.sum _ _ _ fun k _ => (hp i k).mul (gridIdealClear.of_scalar (hr k j))

#print axioms signed_pair_corrected_ideal
end Q484.JointCrystal
