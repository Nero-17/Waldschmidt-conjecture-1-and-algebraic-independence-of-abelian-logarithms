import Mathlib

namespace Q484.JointCrystal
open MvPolynomial

variable {F K E V : Type} [Field F] [Field K] [Field E]
    (φ : F →+* K) (τ : K →+* E) (x : V → K)

theorem chosen_signed_map (P : MvPolynomial V F) :
    τ (eval x (MvPolynomial.map φ P)) = eval₂Hom (τ.comp φ) (τ ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => simp only [map_mul, map_X, eval_X, eval₂Hom_X', hf, Function.comp_apply]

theorem chosen_signed_map_matrix {I J : Type} (P : Matrix I J (MvPolynomial V F)) :
    (P.map (fun f => eval x (MvPolynomial.map φ f))).map τ =
      P.map (eval₂Hom (τ.comp φ) (τ ∘ x)) := by
  ext i j : 1
  exact chosen_signed_map φ τ x (P i j)

theorem chosen_signed_map_matrix_at {I J : Type} {z : V → E} (hz : τ ∘ x = z)
    (P : Matrix I J (MvPolynomial V F)) :
    (P.map (fun f => eval x (MvPolynomial.map φ f))).map τ =
      P.map (eval₂Hom (τ.comp φ) z) := by
  rw [chosen_signed_map_matrix, hz]

#print axioms chosen_signed_map_matrix_at
end Q484.JointCrystal
