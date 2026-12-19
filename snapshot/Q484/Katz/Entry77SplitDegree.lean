import Q484.Katz.Entry77SplitEval

namespace Q484.Katz
open MvPolynomial

theorem entry77SplitDegree {F : Type} [CommSemiring F]
    (q : MvPolynomial Entry77Vars F) {m : Entry77Vars →₀ ℕ} (hm : m ∈ q.support) :
    (entry77Fixed q m).totalDegree + (entry77Moving (F:=F) m).totalDegree ≤ q.totalDegree := by
  classical
  unfold entry77Fixed entry77Moving
  refine (Nat.add_le_add (totalDegree_monomial_le _ _) (totalDegree_monomial_le _ _)).trans
    (le_trans ?_ (le_totalDegree hm))
  rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp), ← Equiv.sum_comp entry77SplitEquiv,
    Fintype.sum_sum_type]
  exact le_rfl

#print axioms entry77SplitDegree
end Q484.Katz
