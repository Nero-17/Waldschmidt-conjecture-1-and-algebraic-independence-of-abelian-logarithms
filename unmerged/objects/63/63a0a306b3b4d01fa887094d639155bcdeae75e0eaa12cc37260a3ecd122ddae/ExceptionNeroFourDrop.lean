import Q484.Crystal.ExceptionNeroCubic
import Q484.Crystal.ExceptionNeroFourCoeff
import Q484.Crystal.ExceptionNeroFiveDiag

namespace Q484.Crystal
variable {K : Type} [Field K] [CharZero K]

/-- A fixed pair of physical readouts works for every choice of the five
right vectors. Taking the alternating coordinate leaves at most three slots. -/
theorem exceptionNeroFourDrop
    (p q : Fin 4 → K × K) (h : (exceptionFourMatrix p q).det ≠ 0)
    (a b : ℕ) (hab : a+b=3) :
    ∃ r s : Fin 5 → K,
      (∀ u : Fin 2 → K, fourPolarRead p q r (fun _ => u) = u 0^a*u 1^b*u 0) ∧
      (∀ u : Fin 2 → K, fourPolarRead p q s (fun _ => u) = u 0^a*u 1^b*u 1) ∧
      ∀ v : Option (Fin 4) → Fin 2 → K,
      (fun g : {M : Matrix (Fin 2) (Fin 2) K // M.det = 1} =>
        g.val.mulVec (v none) 0 * fourPolarRead p q s (fun i => g.val.mulVec (v (some i))) -
        g.val.mulVec (v none) 1 * fourPolarRead p q r (fun i => g.val.mulVec (v (some i)))) ∈
        Submodule.span K (neroCubicRemainders v) := by
  obtain ⟨r,s,R,S,hR,hS,hr,hs⟩ := exceptionNeroFourCoeff p q h a b hab
  refine ⟨r,s,hr,hs,?_⟩
  intro v
  have diag := exceptionNeroFiveDiag R S (fun u => u 0^a*u 1^b)
    (fun u => (hR (fun _ => u)).trans (hr u)) (fun u => (hS (fun _ => u)).trans (hs u))
  have red := exceptionNeroCubic v (neroFiveCoeff R S) diag
  convert red using 1
  funext g
  exact (exceptionNeroFiveCoeff R S (fun i => g.val.mulVec (v i)) |>.trans
    (by rw [hR, hS])).symm

#print axioms exceptionNeroFourDrop
end Q484.Crystal
