import JPackSevenPolyBudget
import JPackSevenClosedParameter
namespace Q484.PackSeven

theorem n7_cross_uniform_closed_parameter {p : ℕ} [Fact p.Prime]
    {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {V G K I H : Type} [NormedAddCommGroup V] [Fintype G] [Fintype K]
    (P : G → K → MvPolynomial I L) (Y : V → K → L)
    (hY : ∀ k, ContinuousAt (fun z => Y z k) 0) {c : ℝ} (hc : 0 < c) :
    ∃ r : ℝ, 0 < r ∧ ∀ (g : G) (x : I → L) (X Z : H → L) (i j : H) (z : V),
      ‖z‖ ≤ r → (∀ t, ‖x t‖ ≤ 1) →
      X i * Z j - X j * Z i = ∑ k, MvPolynomial.eval x (P g k) * (Y z k - Y 0 k) →
      ‖Z j‖ = 1 → ‖X j‖ ≤ 1 → c ≤ ‖X i‖ → c ≤ ‖Z i‖ ∧ Z i ≠ 0 := by
  obtain ⟨δ,hδ,hpoly⟩ := n7_cross_uniform_polynomial_coordinate (p := p) (H := H) P hc
  obtain ⟨r,hr,hrad⟩ := n7_closed_parameter_radius Y hY hδ
  refine ⟨r,hr,?_⟩
  intro g x X Z i j z hz hx he hZj hXj hXi
  exact hpoly g x (fun k => Y z k - Y 0 k) X Z i j hx (hrad z hz) he hZj hXj hXi

end Q484.PackSeven
