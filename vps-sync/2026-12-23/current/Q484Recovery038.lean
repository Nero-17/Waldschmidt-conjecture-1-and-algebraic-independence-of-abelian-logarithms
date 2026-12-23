import JPackSevenPolyBudget
namespace Q484.PackSeven
open MvPolynomial
set_option maxHeartbeats 2000000

theorem n7_recovery038_zero_padding {G K I L : Type} [Fintype G] [Fintype K] [Field L]
    (P : G → K → MvPolynomial I L) (g : G) (k : K) (x : I → L) :
    (P g k).support ⊆ n7_common_support P ∧
    (∀ m : ↥(n7_common_support P), m.val ∉ (P g k).support → (P g k).coeff m.val = 0) ∧
    MvPolynomial.eval x (P g k) = ∑ m : ↥(n7_common_support P),
      (P g k).coeff m.val * m.val.prod (fun i e => x i ^ e) := by
  classical
  refine ⟨?_,?_,n7_eval_common_support P g k x⟩
  · intro m hm
    unfold n7_common_support
    exact Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨k,Finset.mem_univ _,hm⟩⟩
  · intro m hm
    by_contra h
    exact hm (MvPolynomial.mem_support_iff.mpr h)

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

include p in
theorem n7_recovery038_cross_uniform
    {G K I H : Type} [Fintype G] [Fintype K]
    (P : G → K → MvPolynomial I L) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (g : G) (x : I → L) (Δ : K → L)
        (X Z : H → L) (i j : H),
        (∀ t, ‖x t‖ ≤ 1) → (∀ k, ‖Δ k‖ < δ) →
        X i * Z j - X j * Z i = ∑ k, MvPolynomial.eval x (P g k) * Δ k →
        ‖Z j‖ = 1 → ‖X j‖ ≤ 1 → c ≤ ‖X i‖ → c ≤ ‖Z i‖ ∧ Z i ≠ 0 := by
  classical
  let coeff : G → K → ↥(n7_common_support P) → L := fun g k m => (P g k).coeff m.val
  obtain ⟨δ,hδ,hcross⟩ := n7_cross_uniform_coordinate (p := p) (I := H) coeff hc
  refine ⟨δ,hδ,?_⟩
  intro g x Δ X Z i j hx hΔ heq hZj hXj hXi
  let mon : G → K → ↥(n7_common_support P) → L :=
    fun _ _ m => m.val.prod (fun t e => x t ^ e)
  refine hcross g mon Δ X Z i j (fun _ m => n7_monomial_ball x hx m.val) hΔ ?_ hZj hXj hXi
  rw [heq]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun z : L => z * Δ k) (n7_recovery038_zero_padding P g k x).2.2

end Q484.PackSeven


