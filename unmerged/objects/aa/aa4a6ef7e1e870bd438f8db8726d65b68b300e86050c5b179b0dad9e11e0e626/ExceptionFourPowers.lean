import Q484.Crystal.ExceptionFourEuler
namespace Q484.Crystal
open MvPolynomial
noncomputable section
variable {I K : Type} [Field K] [Fintype I]

def fourLeakPure (t : I → ℕ) (a : I × Fin 2 → K) :
    MvPolynomial (I × Fin 2) K :=
  ∏ i, (C (a (i,0)) * X (i,0) + C (a (i,1)) * X (i,1)) ^ t i

end
end Q484.Crystal
