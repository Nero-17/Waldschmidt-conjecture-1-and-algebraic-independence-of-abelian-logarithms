import Q484.HeightFull.ChosenIdealClear
import Q484.SignedFull.ClearSlice

namespace Q484.HeightGrid
open Q484.Tensor Q484.Smooth MvPolynomial NumberField
variable {F V X Y Z W : Type} [Field F] [NumberField F]
variable {D E : Ideal (𝓞 F)} {P Q : MvPolynomial V F}

theorem gridIdealClear.restrict (hp : gridIdealClear D P) (he : E ≤ D) :
    gridIdealClear E P := fun m => (hp m).restrict he

theorem gridIdealClear.raise {m n : ℕ} (hp : gridIdealClear (D^m) P) (hm : m ≤ n) :
    gridIdealClear (D^n) P := hp.restrict (Ideal.pow_le_pow_right hm)

theorem gridIdealClear.of_scalar {c : F} (hc : IdealClears D c) :
    gridIdealClear D (C c : MvPolynomial V F) := by
  classical
  intro m
  rw [coeff_C]
  split
  · exact hc
  · exact fun _ _ => ⟨0, by simp⟩

theorem gridIdealClear.add (hp : gridIdealClear D P) (hq : gridIdealClear D Q) :
    gridIdealClear D (P+Q) := by
  intro m
  intro a ha
  obtain ⟨b,hb⟩ := hp m a ha
  obtain ⟨c,hc⟩ := hq m a ha
  refine ⟨b+c,?_⟩
  change algebraMap (𝓞 F) F a * (P.coeff m + Q.coeff m) = _
  rw [mul_add,hb,hc,map_add]

theorem gridIdealClear.sum (D : Ideal (𝓞 F)) (s : Finset Z) (f : Z → MvPolynomial V F)
    (hf : ∀ i ∈ s, gridIdealClear D (f i)) : gridIdealClear D (∑ i ∈ s, f i) := by
  intro m
  rw [coeff_sum]
  exact IdealClears.sum fun i hi => hf i hi m

theorem gridIdealClear.mul (hp : gridIdealClear D P) (hq : gridIdealClear E Q) :
    gridIdealClear (D*E) (P*Q) := by
  classical
  intro m
  rw [MvPolynomial.as_sum P, Finset.sum_mul, coeff_sum]
  refine IdealClears.sum ?_
  intro i hi
  rw [coeff_monomial_mul']
  split
  · exact (hp i).mul (hq _)
  · exact fun _ _ => ⟨0, by simp⟩

theorem gridIdealClear.one (D : Ideal (𝓞 F)) : gridIdealClear D (1 : MvPolynomial V F) := by
  simpa using (gridIdealClear.of_scalar (V := V) (D := D) (c := (1:F))
    (fun a _ => ⟨a, mul_one _⟩))

theorem gridIdealClear.zero (D : Ideal (𝓞 F)) : gridIdealClear D (0 : MvPolynomial V F) := by
  simpa using (gridIdealClear.of_scalar (V := V) (D := D) (c := (0:F))
    (fun _ _ => ⟨0, by simp⟩))

theorem gridIdealClear.pow (hp : gridIdealClear D P) (n : ℕ) : gridIdealClear (D^n) (P^n) := by
  induction n with
  | zero => rw [pow_zero]; exact gridIdealClear.one _
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hp

variable [Fintype X] [DecidableEq X]

theorem gridIdealClear.matrix_mul
    {A : Matrix Y X (MvPolynomial V F)} {B : Matrix X Z (MvPolynomial V F)}
    (hA : ∀ i j, gridIdealClear D (A i j)) (hB : ∀ i j, gridIdealClear E (B i j))
    (i : Y) (j : Z) : gridIdealClear (D*E) ((A*B) i j) := by
  rw [Matrix.mul_apply]
  exact gridIdealClear.sum _ _ _ (fun k _ => (hA i k).mul (hB k j))

theorem gridIdealClear.word {ops : Z → Matrix X X (MvPolynomial V F)}
    (h : ∀ z i j, gridIdealClear D (ops z i j)) (w : List Z) (i j : X) :
    gridIdealClear (D^w.length) ((w.map ops).prod i j) := by
  induction w generalizing i j with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, Matrix.one_apply]
    split
    · exact gridIdealClear.one _
    · exact gridIdealClear.zero _
  | cons z w ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact gridIdealClear.matrix_mul (h z) ih i j

theorem gridIdealClear.wordBound {ops : Z → Matrix X X (MvPolynomial V F)} {n : ℕ}
    (h : ∀ z i j, gridIdealClear D (ops z i j)) (w : List Z) (hl : w.length ≤ n) (i j : X) :
    gridIdealClear (D^n) ((w.map ops).prod i j) :=
  (gridIdealClear.word h w i j).raise hl

theorem gridIdealClear.slice {dc dout dop din : Ideal (𝓞 F)} {n : ℕ}
    {ops : Z → Matrix X X (MvPolynomial V F)} {words : W → List Z}
    {out : Matrix Y X F} {input : Matrix X Y F} {c : F}
    (hop : ∀ z i j, gridIdealClear dop (ops z i j))
    (ho : ∀ i j, IdealClears dout (out i j))
    (hi : ∀ i j, IdealClears din (input i j))
    (hc : IdealClears dc c)
    (hl : ∀ w, (words w).length ≤ n) (l : W × Y) (k : Y) :
    gridIdealClear (dc * (dout * (dop^n * din)))
      (C c * sliceMatrix ops words (out.map C) (input.map C) l k) := by
  simp only [sliceMatrix, Matrix.of_apply]
  refine (gridIdealClear.of_scalar hc).mul (gridIdealClear.matrix_mul ?_ ?_ _ _)
  · exact fun i j => gridIdealClear.of_scalar (ho i j)
  · refine gridIdealClear.matrix_mul ?_ ?_
    · exact gridIdealClear.wordBound hop _ (hl l.1)
    · exact fun i j => gridIdealClear.of_scalar (hi i j)

#print axioms gridIdealClear.slice
#print axioms gridIdealClear.pow
#print axioms gridIdealClear.add
end Q484.HeightGrid
