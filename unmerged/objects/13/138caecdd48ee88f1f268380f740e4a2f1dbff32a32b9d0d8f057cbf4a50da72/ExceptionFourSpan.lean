import Mathlib
namespace Q484.Crystal
noncomputable section
open Matrix
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

def exceptionFourChoices {A : Type} (p q : Fin 4 → A) : Fin 5 → A × A × A × A :=
  ![(p 0,q 1,p 2,q 3),(p 0,q 1,q 2,p 3),(q 0,p 1,p 2,q 3),
    (p 0,p 1,q 2,q 3),(q 0,q 1,p 2,p 3)]

def exceptionFourRow {A : Type} [CommRing A] (a b c d : A × A) : Fin 5 → A :=
  ![a.1*b.1*c.1*d.1,
    (a.1*b.2+a.2*b.1)*(c.1*d.1)+a.1*b.1*(c.1*d.2+c.2*d.1),
    a.1*b.1*(c.2*d.2)+(a.1*b.2+a.2*b.1)*(c.1*d.2+c.2*d.1)+a.2*b.2*(c.1*d.1),
    (a.1*b.2+a.2*b.1)*(c.2*d.2)+a.2*b.2*(c.1*d.2+c.2*d.1),
    a.2*b.2*c.2*d.2]

def exceptionFourMatrix {A : Type} [CommRing A] (p q : Fin 4 → A × A) :
    Matrix (Fin 5) (Fin 5) A := fun i =>
  let w := exceptionFourChoices p q i
  exceptionFourRow w.1 w.2.1 w.2.2.1 w.2.2.2

def exceptionFourLinear (x y : R) (a : K × K) := a.1 • x + a.2 • y

def exceptionFourProducts (x y : R) (p q : Fin 4 → K × K) (i : Fin 5) : R :=
  let w := exceptionFourChoices p q i
  exceptionFourLinear x y w.1 * exceptionFourLinear x y w.2.1 *
    exceptionFourLinear x y w.2.2.1 * exceptionFourLinear x y w.2.2.2

theorem exceptionFourRowEval (x y : R) (a b c d : K × K) :
    (∑ j : Fin 5, exceptionFourRow a b c d j •
      (![x^4,x^3*y,x^2*y^2,x*y^3,y^4] j)) =
    exceptionFourLinear x y a * exceptionFourLinear x y b *
    exceptionFourLinear x y c * exceptionFourLinear x y d := by
  simp [Fin.sum_univ_succ, exceptionFourRow, exceptionFourLinear, Algebra.smul_def]
  ring

theorem exceptionFourSpan (x y : R) (p q : Fin 4 → K × K)
    (h : (exceptionFourMatrix p q).det ≠ 0) (a b : ℕ) (hab : a+b=4) :
    x^a*y^b ∈ Submodule.span K (Set.range (exceptionFourProducts x y p q)) := by
  let A := exceptionFourMatrix p q
  let V := Submodule.span K (Set.range (exceptionFourProducts x y p q))
  let v : Fin 5 → R := ![x^4,x^3*y,x^2*y^2,x*y^3,y^4]
  have hv (i : Fin 5) : (∑ j, A i j • v j) ∈ V := by
    have he : (∑ j, A i j • v j) = exceptionFourProducts x y p q i :=
      exceptionFourRowEval x y _ _ _ _
    rw [he]
    exact Submodule.subset_span ⟨i,rfl⟩
  have hi : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr h)
  have hm (l : Fin 5) : v l ∈ V := by
    have hs : (∑ i, A⁻¹ l i • (∑ j, A i j • v j)) ∈ V :=
      V.sum_mem fun i _ => V.smul_mem _ (hv i)
    simp only [Finset.smul_sum,smul_smul] at hs
    rw [Finset.sum_comm] at hs
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, hi, Matrix.one_apply,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at hs
    exact hs
  have hb : b ≤ 4 := by omega
  have ha : a = 4-b := by omega
  subst a
  change _ ∈ V
  interval_cases b
  · simpa [v] using hm 0
  · simpa [v] using hm 1
  · simpa [v] using hm 2
  · simpa [v] using hm 3
  · simpa [v] using hm 4

#print axioms exceptionFourSpan
end
end Q484.Crystal
