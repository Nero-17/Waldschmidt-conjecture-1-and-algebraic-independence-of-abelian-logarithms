import JPackSevenMonomialBall
namespace Q484.PackSeven
open MvPolynomial
set_option maxHeartbeats 1800000
section
variable {G K I L : Type} [Fintype G] [Fintype K] [Field L]

noncomputable def n7_common_support (P : G → K → MvPolynomial I L) : Finset (I →₀ ℕ) := by
  classical
  exact Finset.univ.biUnion (fun g => Finset.univ.biUnion (fun k => (P g k).support))

theorem n7_eval_common_support (P : G → K → MvPolynomial I L) (g : G) (k : K) (x : I → L) :
    MvPolynomial.eval x (P g k) = ∑ m : ↥(n7_common_support P),
      (P g k).coeff m.val * m.val.prod (fun i e => x i ^ e) := by
  classical
  have hs : (P g k).support ⊆ n7_common_support P := by
    intro m hm
    unfold n7_common_support
    exact Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨k,Finset.mem_univ _,hm⟩⟩
  calc
    MvPolynomial.eval x (P g k) = ∑ m ∈ (P g k).support,
        (P g k).coeff m * m.prod (fun i e => x i ^ e) := by
      conv_lhs => rw [MvPolynomial.as_sum (P g k)]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [MvPolynomial.eval_monomial]
    _ = ∑ m ∈ n7_common_support P,
        (P g k).coeff m * m.prod (fun i e => x i ^ e) := by
      apply Finset.sum_subset hs
      intro m _ hm
      have hz : (P g k).coeff m = 0 := by
        by_contra h
        exact hm (MvPolynomial.mem_support_iff.mpr h)
      rw [hz,zero_mul]
    _ = _ := by rw [← Finset.sum_coe_sort]
end

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

include p in
theorem n7_cross_uniform_polynomial_coordinate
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
  exact congrArg (fun z : L => z * Δ k) (n7_eval_common_support P g k x)

end Q484.PackSeven


