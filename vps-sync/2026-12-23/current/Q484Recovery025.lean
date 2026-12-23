import Q484Recovery037
import Q484Recovery038
namespace Q484.PackSeven
set_option maxHeartbeats 2400000
theorem n7_recovery025_uniform_budget
    (p : ℕ) [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {G K I : Type} [Fintype G] [Fintype K]
    (P : G → K → MvPolynomial (I ⊕ I ⊕ I) L) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧
      (∀ g k, ∀ m : ↥(n7_common_support P), ‖(P g k).coeff m.val‖ ≤ B) ∧
      ∀ (g : G) (X Y Z : I → L) (Δ : K → L) (i j : I),
      (∀ t, ‖X t‖ ≤ 1) → (∀ t, ‖Y t‖ ≤ 1) → (∀ t, ‖Z t‖ ≤ 1) →
      (∀ k, ‖Δ k‖ < c / B) →
      X i * Z j - X j * Z i =
        ∑ k, MvPolynomial.eval (Sum.elim X (Sum.elim Y Z)) (P g k) * Δ k →
      ‖Z j‖ = 1 → c ≤ ‖X i‖ →
      ‖X i * Z j - X j * Z i‖ < c ∧ c ≤ ‖Z i‖ ∧ Z i ≠ 0 := by
  classical
  obtain ⟨b,_,hb,_,_,hbnd⟩ := common_finite_bounds hc
    (fun t : G × K × ↥(n7_common_support P) => ‖(P t.1 t.2.1).coeff t.2.2.val‖)
    (fun _ => (1 : ℝ)) (fun _ => zero_lt_one)
  have bound (g : G) (k : K) (m : ↥(n7_common_support P)) :
      ‖(P g k).coeff m.val‖ < b + 1 :=
    ((hbnd (g,k,m)).1).trans_lt (by linarith)
  refine ⟨b+1,by positivity,fun g k m => (bound g k m).le,?_⟩
  intro g X Y Z Δ i j hX hY hZ hΔ he hunit hi
  have hcross : ‖X i * Z j - X j * Z i‖ < c := by
    rw [he]
    apply n7_finite_sum_norm_lt (p := p) Finset.univ _ hc
    intro k _
    have hinner : ‖MvPolynomial.eval (Sum.elim X (Sum.elim Y Z)) (P g k)‖ < b+1 := by
      rw [(n7_recovery038_zero_padding P g k (Sum.elim X (Sum.elim Y Z))).2.2]
      apply n7_finite_sum_norm_lt (p := p) Finset.univ _ (by positivity)
      intro m _
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (n7_graph_monomial_ball X Y Z hX hY hZ m.val)).trans_lt (bound g k m)
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_right hinner.le (norm_nonneg _)).trans_lt
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < b+1)).mp (hΔ k)
  have h := n7_cross_coordinate_lower (p := p) X Z i j hunit (hX j) hi hcross
  exact ⟨hcross,h,norm_pos_iff.mp (hc.trans_le h)⟩
end Q484.PackSeven
