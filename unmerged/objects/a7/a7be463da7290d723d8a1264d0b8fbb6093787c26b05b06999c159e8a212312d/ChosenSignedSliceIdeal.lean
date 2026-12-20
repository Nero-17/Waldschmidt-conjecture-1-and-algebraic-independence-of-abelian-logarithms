import Q484.SignedFull.DirectFinalJetProductHeight
import Q484.HeightFull.ChosenIdealWord
import Q484.JointCrystal.ManyArithmeticFinalSlot
namespace Q484.JointCrystal
open Q484.Signed.Direct Q484.CrystalFull Q484.Crystal Q484.Criterion Q484.Tensor
open Q484.HeightGrid Q484.Smooth NumberField MvPolynomial
variable {I J S F : Type} [Field F] [NumberField F]

theorem manyScalarPolynomial_integral (w : ℕ) :
    gridIdealClear ⊤ (manyScalarPolynomial F S (SignedSlot I J S) w Sum.inr) := by
  classical
  let a : Option (Letter S) → SignedSlot I J S := Sum.inr
  let P : MvPolynomial (SignedSlot I J S) (𝓞 F) :=
    1 - X (a none) * X (a (some (none,0,0))) ^ (2*w)
  intro m z _
  refine ⟨z * P.coeff m, ?_⟩
  rw [map_mul, ← coeff_map]
  simp [P,a,manyScalarPolynomial]

theorem signedSlot_slice_ideal (w : ℕ)
    {Z W X₀ Y : Type} [Fintype X₀] [DecidableEq X₀]
    (op : Z → Matrix X₀ X₀ (MvPolynomial (FinalParam I J S) F))
    (words : W → List Z) (out : Matrix Y X₀ F) (input : Matrix X₀ Y F)
    {D dout din : Ideal (𝓞 F)} {n : ℕ}
    (hop : ∀ z i j, gridIdealClear D (rename signedSlot (op z i j)))
    (ho : ∀ i j, IdealClears dout (out i j))
    (hi : ∀ i j, IdealClears din (input i j))
    (hl : ∀ u, (words u).length ≤ n) (l : W × Y) (k : Y) :
    gridIdealClear (dout * (D^n * din))
      (sliceMatrix (fun z => (op z).map (rename signedSlot)) words
        (manyScalarPolynomial F S (SignedSlot I J S) w Sum.inr • out.map C) (input.map C) l k) := by
  simp only [sliceMatrix, Matrix.of_apply]
  refine gridIdealClear.matrix_mul ?_ (gridIdealClear.matrix_mul ?_ ?_) _ _
  · intro i j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    simpa using (manyScalarPolynomial_integral (I:=I) (J:=J) (S:=S) (F:=F) w).mul
      (gridIdealClear.of_scalar (ho i j))
  · exact gridIdealClear.wordBound (ops:=fun z => (op z).map (rename signedSlot))
      hop _ (hl l.1)
  · exact fun i j => gridIdealClear.of_scalar (hi i j)

#print axioms signedSlot_slice_ideal
end Q484.JointCrystal
