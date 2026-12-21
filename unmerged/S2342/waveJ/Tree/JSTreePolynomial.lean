import Mathlib
namespace Q484.Compression.JKTreeBasis
open Polynomial

theorem tensor_zero_unique (e n : ℕ) (s : Finset ℂ)
    (hs : s.card = n * e + 1)
    (p q : ℂ[X]) (hp : p.natDegree ≤ n * e)
    (hq : q.natDegree ≤ n * e)
    (he : ∀ x ∈ s, p.eval x = q.eval x) :
    p.eval 0 = q.eval 0 := by
  classical
  by_cases h : p - q = 0
  · rw [sub_eq_zero.mp h]
  have sub : s ⊆ (p - q).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots h]
    change (p - q).eval x = 0
    rw [Polynomial.eval_sub, he x hx, sub_self]
  have bound : s.card ≤ n * e := by
    calc
      s.card ≤ (p - q).roots.toFinset.card := Finset.card_le_card sub
      _ ≤ (p - q).roots.card := Multiset.toFinset_card_le _
      _ ≤ (p - q).natDegree := Polynomial.card_roots' _
      _ ≤ max p.natDegree q.natDegree := Polynomial.natDegree_sub_le _ _
      _ ≤ n * e := max_le hp hq
  omega

theorem tensor_coordinate_degree {ι : Type*}
    (s : Finset ι) (f : ι → ℂ[X]) (e : ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ e) :
    (∏ i ∈ s, f i).natDegree ≤ s.card * e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.add_mul, one_mul, Nat.add_comm (s.card * e)]
    exact (Polynomial.natDegree_mul_le _ _).trans
      (Nat.add_le_add (h i (Finset.mem_insert_self _ _))
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))
end Q484.Compression.JKTreeBasis
