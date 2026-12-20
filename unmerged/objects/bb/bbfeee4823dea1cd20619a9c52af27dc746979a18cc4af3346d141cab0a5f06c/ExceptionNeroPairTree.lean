import Q484.Crystal.ExceptionNeroBinary
import Q484.Crystal.ExceptionNeroPairErase

namespace Q484.Crystal
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- The leaves of the alternating contraction tree are diagonal evaluations.
Every branch erases both occupied slots before choosing its next edge. -/
inductive NeroPairLeaf (K : Type) [Field K] [Module K V] : {I : Type} → [Fintype I] → [DecidableEq I] →
    ((I → Fin 2) → V) → V → Prop where
  | diagonal {I : Type} [Fintype I] [DecidableEq I] (x : (I → Fin 2) → V) (z : K) :
      NeroPairLeaf (K := K) x (∑ p, z ^ neroBinaryWeight p • x p)
  | pair {I : Type} [Fintype I] [DecidableEq I] (x : (I → Fin 2) → V)
      (i j : I) (h : i ≠ j) (v : V)
      (leaf : NeroPairLeaf (K := K) (neroPairDiff x i j) v) :
      NeroPairLeaf (K := K) x v

theorem exceptionNeroPairTree {I : Type} [Fintype I] [DecidableEq I]
    (x : (I → Fin 2) → V) (S : Submodule K V)
    (leaves : ∀ v, NeroPairLeaf (K := K) x v → v ∈ S) (p : I → Fin 2) : x p ∈ S := by
  suffices aux : ∀ n : ℕ, ∀ (J : Type) [Fintype J] [DecidableEq J], Fintype.card J = n →
      ∀ y : (J → Fin 2) → V, (∀ v, NeroPairLeaf (K := K) y v → v ∈ S) →
        ∀ q, y q ∈ S from aux _ I rfl x leaves p
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro J _ _ hn y hy q
    refine exceptionNeroReverse S y (exceptionNeroPairSwap S y ?_) (fun z => hy _ (.diagonal y z)) q
    intro i j hij r
    exact ih _ (hn ▸ exceptionNeroPairLess i j : Fintype.card {k : J // k ≠ i ∧ k ≠ j} < n)
      _ rfl (neroPairDiff y i j) (fun v hv => hy v (.pair y i j hij v hv)) r

#print axioms exceptionNeroPairTree
end Q484.Crystal

