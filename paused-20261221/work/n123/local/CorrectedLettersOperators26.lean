import Q484.OnePlaceFull.Letters
namespace Q484.OnePlaceFull
open Q484.Smooth MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {F X J Ξ V K : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
  [NormedField K] [IsUltrametricDist K] {n : ℕ}
theorem correctedLettersOperators26
    (letters : Ξ → Matrix X X F) (indices : Finset ℕ)
    (coeff : Fin n × Bool → ℕ → F) (digits : Fin n × Bool → ℕ → List Ξ)
    (target : Fin n × Bool → Matrix X X F) (out : Matrix J X F) (input : Matrix X J F)
    (L : ℕ) (budget : ℝ)
    (hlen : ∀ t j, j ∈ indices → (digits t j).length ≤ L)
    (h : JointLetters letters indices coeff digits
      (target - (fun t => ∑ j ∈ indices, coeff t j • ((digits t j).map letters).prod))
      out input L budget) :
    JointOperators target out input budget := by
  have hop := h.operators hlen
  rw [add_comm, sub_add_cancel] at hop
  exact hop

#print axioms correctedLettersOperators26
end Q484.OnePlaceFull
