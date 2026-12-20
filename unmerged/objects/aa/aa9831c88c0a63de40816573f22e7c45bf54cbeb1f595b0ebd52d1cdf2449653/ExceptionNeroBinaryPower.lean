import Q484.Crystal.ExceptionFourPowersCoeff

namespace Q484.Crystal
open Finset

variable {I K V : Type} [Fintype I]

def neroBinaryWeight (p : I → Fin 2) : ℕ :=
  (univ.filter (fun i => p i = 1)).card

theorem exceptionNeroBinaryPower [DecidableEq I] [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (S : Submodule K V) (x : (I → Fin 2) → V)
    (h : ∀ z : K, (∑ p : I → Fin 2, z ^ neroBinaryWeight p • x p) ∈ S)
    (p : I → Fin 2) :
    (∑ q ∈ univ.filter (fun q => neroBinaryWeight q = neroBinaryWeight p), x q) ∈ S := by
  have bound (q : I → Fin 2) : neroBinaryWeight q ≤ Fintype.card I :=
    (card_filter_le _ _).trans_eq (card_univ)
  refine fourLeakPowerCoeff S (Fintype.card I)
    (fun j => ∑ q ∈ univ.filter (fun q => neroBinaryWeight q = j), x q)
    ?_ _ (bound p)
  intro z
  have he : (∑ j ∈ range (Fintype.card I + 1),
      ∑ q ∈ univ.filter (fun q => neroBinaryWeight q = j),
        z ^ neroBinaryWeight q • x q) = ∑ q, z ^ neroBinaryWeight q • x q :=
    sum_fiberwise_of_maps_to (fun q _ => mem_range.mpr (Nat.lt_succ_of_le (bound q))) _
  have hz := h z
  rw [← he] at hz
  refine Eq.mp (congrArg (fun v => v ∈ S) ?_) hz
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  exact sum_congr rfl fun q hq => by rw [(mem_filter.mp hq).2]

#print axioms exceptionNeroBinaryPower
end Q484.Crystal
