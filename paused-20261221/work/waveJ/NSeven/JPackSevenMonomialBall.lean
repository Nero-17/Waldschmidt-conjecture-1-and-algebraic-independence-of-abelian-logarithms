import JPackSevenCrossBudget
namespace Q484.PackSeven

theorem n7_monomial_ball {I L : Type*} [NontriviallyNormedField L]
    (x : I → L) (hx : ∀ i, ‖x i‖ ≤ 1) (m : I →₀ ℕ) :
    ‖m.prod (fun i n => x i ^ n)‖ ≤ 1 := by
  classical
  change ‖∏ i ∈ m.support, x i ^ m i‖ ≤ 1
  suffices h : ∀ s : Finset I, ‖∏ i ∈ s, x i ^ m i‖ ≤ 1 from h m.support
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) ih).trans
      (pow_le_one₀ (norm_nonneg _) (hx i))

theorem n7_graph_monomial_ball {I L : Type*} [NontriviallyNormedField L]
    (X Y Z : I → L) (hx : ∀ i, ‖X i‖ ≤ 1) (hy : ∀ i, ‖Y i‖ ≤ 1)
    (hz : ∀ i, ‖Z i‖ ≤ 1) (m : (I ⊕ I ⊕ I) →₀ ℕ) :
    ‖m.prod (fun i n => Sum.elim X (Sum.elim Y Z) i ^ n)‖ ≤ 1 := by
  apply n7_monomial_ball
  rintro (i | (i | i))
  · exact hx i
  · exact hy i
  · exact hz i

end Q484.PackSeven

