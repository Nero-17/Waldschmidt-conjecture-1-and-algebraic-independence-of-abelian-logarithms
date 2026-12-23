import Q484Recovery025
import Q484Recovery039

namespace Q484.PackSeven

theorem n7_cross_closed_ball
    (p : ℕ) [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {G K I : Type} [Fintype G] [Fintype K]
    (P : G → K → MvPolynomial (I ⊕ I ⊕ I) L) {c : ℝ} (hc : 0 < c)
    {V : Type} [PseudoMetricSpace V] (o : V) (a : G → K → V → L)
    (ha : ∀ g k, ContinuousAt (a g k) o) :
    ∃ B r : ℝ, 0 < B ∧ 0 < r ∧
      (∀ g k, ∀ m : ↥(n7_common_support P), ‖(P g k).coeff m.val‖ ≤ B) ∧
      (∀ x ∈ Metric.closedBall o r, ∀ g k, ‖a g k x - a g k o‖ < c / B) ∧
      ∀ x ∈ Metric.closedBall o r, ∀ (g : G) (X Y Z : I → L) (i j : I),
      (∀ t, ‖X t‖ ≤ 1) → (∀ t, ‖Y t‖ ≤ 1) → (∀ t, ‖Z t‖ ≤ 1) →
      X i * Z j - X j * Z i =
        ∑ k, MvPolynomial.eval (Sum.elim X (Sum.elim Y Z)) (P g k) * (a g k x - a g k o) →
      ‖Z j‖ = 1 → c ≤ ‖X i‖ →
      ‖X i * Z j - X j * Z i‖ < c ∧ c ≤ ‖Z i‖ ∧ Z i ≠ 0 := by
  obtain ⟨B, hB, coeff, cross⟩ := n7_recovery025_uniform_budget p P hc
  obtain ⟨r, hr, small⟩ := n7_recovery039_uniform_radius o
    (fun s : G × K => a s.1 s.2) (fun s => ha s.1 s.2) (c / B) (div_pos hc hB)
  refine ⟨B, r, hB, hr, coeff, fun x hx g k => small x hx (g,k), ?_⟩
  intro x hx g X Y Z i j hX hY hZ
  exact cross g X Y Z (fun k => a g k x - a g k o) i j hX hY hZ
    (fun k => small x hx (g,k))

#print axioms n7_cross_closed_ball
end Q484.PackSeven
