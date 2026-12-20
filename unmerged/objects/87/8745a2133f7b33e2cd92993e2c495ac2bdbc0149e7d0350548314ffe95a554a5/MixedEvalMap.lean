import Mathlib
namespace Q484.ChartPhysical
open MvPolynomial
variable {F : Type} [Field F]
theorem mixedEvalMap {I : Type} (ψ : F →+* ℂ) (v : I → F) (Q : MvPolynomial I F) :
    ψ (eval v Q) = eval (ψ ∘ v) (MvPolynomial.map ψ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha =>
    simp only [map_mul, MvPolynomial.map_X, eval_X, ha, Function.comp_apply]


end Q484.ChartPhysical
