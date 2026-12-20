import Q484.SingleCrystal.DyadicStreamLetters
import Q484.HeightFull.ChosenIdealWord
import Q484.HeightFull.ChosenIdealNode
namespace Q484.SingleCrystal
open Q484.HeightGrid Q484.Tensor NumberField MvPolynomial Q484.Division Q484.Smooth
open scoped Classical
variable {F V X Z Y R W : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
    {A D : Ideal (𝓞 F)} {p n : ℕ}
    {P : Z → Matrix X X (MvPolynomial V F)}
    {digits : R → ℕ → List Z} {weight : R → ℕ → F} {corr : R → Matrix X X F}
    {T : Finset ℕ}

theorem streamRawClear (hp : ∀ z i j, gridIdealClear D (P z i j))
    (hd : ∀ r j, j ∈ T → (digits r j).length ≤ p)
    (hw : ∀ r j, IdealClears A (weight r j))
    (hc : ∀ r i j, IdealClears (A^2) (corr r i j)) (r : R) (i j : X) :
    gridIdealClear (A^2 * D^p) (rawPoly P digits weight corr T r i j) := by
  simp only [rawPoly,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply]
  refine gridIdealClear.add (gridIdealClear.sum _ _ _ ?_)
    ((gridIdealClear.of_scalar (hc r i j)).restrict Ideal.mul_le_left)
  intro l hl
  have h : A^2 ≤ A := by rw [pow_two]; exact Ideal.mul_le_left
  exact (gridIdealClear.of_scalar ((hw r l).restrict h)).mul
    (gridIdealClear.wordBound hp _ (hd r l hl) i j)

theorem streamSliceClear (hp : ∀ z i j, gridIdealClear D (P z i j))
    (hd : ∀ r j, j ∈ T → (digits r j).length ≤ p)
    (hw : ∀ r j, IdealClears A (weight r j))
    (hc : ∀ r i j, IdealClears (A^2) (corr r i j))
    {out : Matrix Y X F} {input : Matrix X Y F}
    (ho : ∀ i j, IdealClears A (out i j)) (hi : ∀ i j, IdealClears A (input i j))
    {words : W → List R} (hl : ∀ w, (words w).length ≤ n) (l : W × Y) (k : Y) :
    gridIdealClear (A * ((A^2 * D^p)^n * A))
      (sliceMatrix (rawPoly P digits weight corr T) words (out.map C) (input.map C) l k) := by
  simpa only [map_one,one_mul] using gridIdealClear.slice
    (streamRawClear hp hd hw hc) ho hi
    (show IdealClears (1 : Ideal (𝓞 F)) (1:F) from fun a _ => ⟨a,mul_one _⟩) hl l k

#print axioms streamRawClear
#print axioms streamSliceClear
end Q484.SingleCrystal
