import Q484.Crystal.ExceptionNeroEvenProducts
import Q484.Crystal.ExceptionNeroDense

namespace Q484.Crystal
open MvPolynomial
variable {I L : Type} [Field L]

def neroEvenCoordinates (g : I → NeroSL L) (t : I × Fin 2 × Fin 2) : L :=
  (g t.1).val t.2.1 t.2.2

private theorem neroWordPoly (i : I) (n : ℕ) (f : NeroSL L → L)
    (hf : f ∈ exceptionFourWords (neroDropLinear L) {1} n) :
    ∃ Q : MvPolynomial (I × Fin 2 × Fin 2) L, ∀ g : I → NeroSL L,
      f (g i) = eval (neroEvenCoordinates g) Q := by
  induction n generalizing f with
  | zero =>
    change f ∈ ({1} : Set (NeroSL L → L)) at hf
    rw [Set.mem_singleton_iff] at hf
    subst f
    exact ⟨1, fun g => (map_one _).symm⟩
  | succ n ih =>
    obtain ⟨_,⟨v,j,rfl⟩,w,hw,rfl⟩ := hf
    obtain ⟨Q,hQ⟩ := ih w hw
    refine ⟨(∑ k : Fin 2, X (i,j,k) * C (v k)) * Q, ?_⟩
    intro g
    change (g i).val.mulVec v j * w (g i) = _
    simp only [Matrix.mulVec,dotProduct,hQ,map_mul,map_sum,eval_X,eval_C,neroEvenCoordinates]

private theorem neroSpanPoly {α : Type} (a : (I → NeroSL L) → α) (S : Set (α → L))
    (base : ∀ f ∈ S, ∃ Q : MvPolynomial (I × Fin 2 × Fin 2) L, ∀ g : I → NeroSL L,
      f (a g) = eval (neroEvenCoordinates g) Q)
    (f : α → L) (hf : f ∈ Submodule.span L S) :
    ∃ Q : MvPolynomial (I × Fin 2 × Fin 2) L, ∀ g : I → NeroSL L,
      f (a g) = eval (neroEvenCoordinates g) Q := by
  induction hf using Submodule.span_induction with
  | mem f h => exact base f h
  | zero => exact ⟨0,fun _ => (map_zero _).symm⟩
  | add f h _ _ ha hb =>
    obtain ⟨P,hP⟩ := ha
    obtain ⟨Q,hQ⟩ := hb
    exact ⟨P+Q,fun g => by simp only [Pi.add_apply,hP,hQ,map_add]⟩
  | smul c f _ ha =>
    obtain ⟨P,hP⟩ := ha
    exact ⟨C c * P, fun g => by simp only [Pi.smul_apply,smul_eq_mul,hP,map_mul,eval_C]⟩

variable [Fintype I]

theorem exceptionNeroEvenPoly (M : I → ℕ) (P : (I → NeroSL L) → L)
    (hP : P ∈ neroEvenProducts L M) :
    ∃ Q : MvPolynomial (I × Fin 2 × Fin 2) L, ∀ g : I → NeroSL L,
      P g = eval (neroEvenCoordinates g) Q := by
  unfold neroEvenProducts at hP
  refine neroSpanPoly (fun g : I → NeroSL L => g) _ ?_ P hP
  rintro _ ⟨n,F,hF,rfl⟩
  have each (i : I) := neroSpanPoly (fun g : I → NeroSL L => g i)
    (exceptionFourWords (neroDropLinear L) {1} (n i)) (neroWordPoly i (n i)) (F i) (hF i).2.2
  choose Q hQ using each
  refine ⟨∏ i, Q i, ?_⟩
  intro g
  simp only [map_prod,hQ]

theorem exceptionNeroEvenPolyComplex (M : I → ℕ) (P : (I → NeroSL ℂ) → ℂ)
    (hP : P ∈ neroEvenProducts ℂ M) :
    ∃ Q : MvPolynomial (I × Fin 2 × Fin 2) ℂ, ∀ g : I → NeroSL ℂ,
      P g = eval (neroCoordinates g) Q :=
  exceptionNeroEvenPoly M P hP

#print axioms exceptionNeroEvenPoly
#print axioms exceptionNeroEvenPolyComplex
end Q484.Crystal
