import Q484.Crystal.ExceptionFourEulerSpan

namespace Q484.Crystal
open MvPolynomial
noncomputable section
variable {I K : Type} [Field K] [DecidableEq I]
local notation "P" => MvPolynomial (I × Fin 2) K

def fourLeakCount : List (I × Fin 2) → I → ℕ
  | [] => 0
  | z :: l => fourEulerUp (fourLeakCount l) z.1

def fourLeakDiff (l : List (I × Fin 2)) (f : P) : P :=
  l.foldr (fun z p => pderiv z p) f

theorem fourLeakDiff_jet {L : Set P} {f : P} (hf : f ∈ L) (l : List (I × Fin 2)) :
    FourEulerJet L (fourLeakCount l) (fourLeakDiff l f) := by
  induction l with
  | nil => exact FourEulerJet.base hf
  | cons z l ih => exact FourEulerJet.step z.1 z.2 ih

theorem fourLeakDiff_add (l : List (I × Fin 2)) (f g : P) :
    fourLeakDiff l (f+g) = fourLeakDiff l f + fourLeakDiff l g := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    change pderiv z (fourLeakDiff l (f+g)) = pderiv z (fourLeakDiff l f) + pderiv z (fourLeakDiff l g)
    rw [ih,map_add]

theorem fourLeakDiff_smul (l : List (I × Fin 2)) (c : K) (f : P) :
    fourLeakDiff l (c • f) = c • fourLeakDiff l f := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    change pderiv z (fourLeakDiff l (c • f)) = c • pderiv z (fourLeakDiff l f)
    rw [ih]
    exact (pderiv z).toLinearMap.map_smul c _

#print axioms fourLeakDiff_jet
#print axioms fourLeakDiff_smul
end
end Q484.Crystal
