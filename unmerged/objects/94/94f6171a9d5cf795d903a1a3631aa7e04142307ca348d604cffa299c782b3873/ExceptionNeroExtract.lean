import Mathlib

namespace Q484.Crystal
open Polynomial

theorem exceptionNeroExtract {K I : Type} [Field K] [Fintype I] {n : ℕ}
    (nodes : Fin (n+1) ↪ K) (p : I → Polynomial K) (hp : ∀ i, (p i).natDegree ≤ n)
    (c : I → K) (h : ∀ t : K, ∑ i, c i * (p i).eval t = 0) :
    ∑ i, c i * (p i).coeff n = 0 := by
  classical
  let f := ∑ i, C (c i) * p i
  have hd : f.natDegree ≤ n := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hp i)
  have hz : f = 0 := by
    by_contra hn
    have sub : Finset.univ.map nodes ⊆ f.roots.toFinset := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hn, Polynomial.IsRoot.def]
      simpa only [f, Polynomial.eval_finsetSum, eval_mul, eval_C] using h (nodes j)
    have hc := (Finset.card_le_card sub).trans
      (f.roots.toFinset_card_le.trans ((Polynomial.card_roots' f).trans hd))
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hc
    exact Nat.not_succ_le_self n hc
  have hc := congrArg (fun q : Polynomial K => q.coeff n) hz
  simpa only [f, Polynomial.finsetSum_coeff, coeff_C_mul, coeff_zero] using hc

#print axioms exceptionNeroExtract
end Q484.Crystal
