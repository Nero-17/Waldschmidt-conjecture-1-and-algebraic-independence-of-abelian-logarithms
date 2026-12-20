import Mathlib

namespace Q484.Crystal
open Finset Matrix

theorem exceptionNeroWeightValue {I J K : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [Field K] (port : J → I) (u col : J → Fin 2)
    (s : I → K) (hs : ∀ i, s i ≠ 0) (A : J → Matrix (Fin 2) (Fin 2) K)
    (balance : ∀ i, ((univ.filter fun j => port j = i).filter fun j => u j = 0).card =
      ((univ.filter fun j => port j = i).filter fun j => u j = 1).card) :
    (∏ j, (!![s (port j),0;0,(s (port j))⁻¹] * A j) (u j) (col j)) =
    ∏ j, A j (u j) (col j) := by
  let d (i : I) (r : Fin 2) := if r = 0 then s i else (s i)⁻¹
  have row (j : J) : (!![s (port j),0;0,(s (port j))⁻¹] * A j) (u j) (col j) =
      d (port j) (u j) * A j (u j) (col j) := by
    generalize u j = r
    fin_cases r <;> simp [d, Matrix.mul_apply, Fin.sum_univ_two]
  simp_rw [row]
  rw [Finset.prod_mul_distrib, ← Finset.prod_fiberwise univ port (fun j => d (port j) (u j))]
  suffices (∏ i, ∏ j ∈ univ.filter (fun j => port j = i), d (port j) (u j)) = 1 by
    rw [this, one_mul]
  refine Finset.prod_eq_one fun i _ => ?_
  let t := univ.filter fun j => port j = i
  have eq : (∏ j ∈ t, d (port j) (u j)) = ∏ j ∈ t, d i (u j) :=
    Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  rw [eq, ← Finset.prod_fiberwise t u (fun j => d i (u j))]
  have block (r : Fin 2) : (∏ j ∈ t.filter (fun j => u j = r), d i (u j)) =
      d i r ^ (t.filter (fun j => u j = r)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  rw [Fin.prod_univ_two, block, block]
  unfold t
  rw [balance i]
  simp [d, hs i]

#print axioms exceptionNeroWeightValue
end Q484.Crystal

