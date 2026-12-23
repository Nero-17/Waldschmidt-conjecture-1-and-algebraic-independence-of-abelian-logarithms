import JPackSevenPolyBudget
namespace Q484.PackSeven
set_option maxHeartbeats 2400000
variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

include p in
theorem n7_recovery037_graph_cross
    {G K I : Type} [Fintype G] [Fintype K]
    (P : G → K → MvPolynomial (I ⊕ I ⊕ I) L) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (g : G) (X Y Z : I → L) (Δ : K → L) (i j : I),
      (∀ t, ‖X t‖ ≤ 1) → (∀ t, ‖Y t‖ ≤ 1) → (∀ t, ‖Z t‖ ≤ 1) →
      (∀ k, ‖Δ k‖ < δ) →
      X i * Z j - X j * Z i =
        ∑ k, MvPolynomial.eval (Sum.elim X (Sum.elim Y Z)) (P g k) * Δ k →
      ‖Z j‖ = 1 → c ≤ ‖X i‖ →
      (∀ m : (I ⊕ I ⊕ I) →₀ ℕ, ‖m.prod (fun t e => Sum.elim X (Sum.elim Y Z) t ^ e)‖ ≤ 1) ∧
        c ≤ ‖Z i‖ ∧ Z i ≠ 0 := by
  classical
  let coeff : G → K → ↥(n7_common_support P) → L := fun g k m => (P g k).coeff m.val
  obtain ⟨δ,hδ,hcross⟩ := n7_cross_uniform_coordinate (p := p) (I := I) coeff hc
  refine ⟨δ,hδ,?_⟩
  intro g X Y Z Δ i j hX hY hZ hΔ heq hZj hXi
  have hm := n7_graph_monomial_ball X Y Z hX hY hZ
  let mon : G → K → ↥(n7_common_support P) → L :=
    fun _ _ m => m.val.prod (fun t e => Sum.elim X (Sum.elim Y Z) t ^ e)
  refine ⟨hm,hcross g mon Δ X Z i j (fun _ m => hm m.val) hΔ ?_ hZj (hX j) hXi⟩
  rw [heq]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun z : L => z * Δ k) (n7_eval_common_support P g k (Sum.elim X (Sum.elim Y Z)))

end Q484.PackSeven
