import Q484.Crystal.ExceptionNeroEvenRelation
import Q484.Crystal.ExceptionNeroPeterUnits

namespace Q484.Crystal
open MvPolynomial
variable {I L : Type} [Field L]

def neroEvenCoordsN6 (x : I → NeroSL L) (t : I × Fin 3) : L :=
  ![(x t.1).val 0 0 * (x t.1).val 0 0, (x t.1).val 0 0 * (x t.1).val 0 1,
    (x t.1).val 0 0 * (x t.1).val 1 0] t.2

theorem neroEvenCoordsN6_sign (x y : I → NeroSL L)
    (h : ∀ i, (y i).val = (x i).val ∨ (y i).val = -(x i).val) :
    neroEvenCoordsN6 x = neroEvenCoordsN6 y := by
  funext t
  rcases h t.1 with he | he <;>
    simp only [neroEvenCoordsN6, he, Matrix.neg_apply, neg_mul_neg]

theorem neroEvenEvalN6_sign (f : MvPolynomial (I × Fin 3) L) (x y : I → NeroSL L)
    (h : ∀ i, (y i).val = (x i).val ∨ (y i).val = -(x i).val) :
    eval (neroEvenCoordsN6 x) f = eval (neroEvenCoordsN6 y) f := by
  rw [neroEvenCoordsN6_sign x y h]

theorem neroEvenCoordsN6_fin {s : ℕ} (x : Fin s → NeroSL L) :
    neroEvenCoordsN6 x = neroEvenEntry (fun i => (x i).val) := rfl

#print axioms neroEvenCoordsN6_sign
#print axioms neroEvenEvalN6_sign
#print axioms neroEvenCoordsN6_fin
end Q484.Crystal
