import JPackSevenCrossLower
import JPackSevenWeil
namespace Q484.PackSeven
variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

include p in
theorem n7_finite_sum_norm_lt {ι : Type*}
    (s : Finset ι) (f : ι → L) {c : ℝ} (hc : 0 < c)
    (hf : ∀ i ∈ s, ‖f i‖ < c) : ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h₁ := hf a (Finset.mem_insert_self _ _)
    have h₂ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rcases le_total ‖f a‖ ‖∑ i ∈ s, f i‖ with h | h
    · exact (n7_ball_add p L _ _ h).trans_lt h₂
    · rw [add_comm (f a)]
      exact (n7_ball_add p L _ _ h).trans_lt h₁

include p in
theorem n7_cross_uniform_coordinate
    {G K M I : Type*} [Fintype G] [Fintype K] [Fintype M]
    (coeff : G → K → M → L) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (g : G) (mon : G → K → M → L) (Δ : K → L)
        (X Z : I → L) (i j : I),
        (∀ k m, ‖mon g k m‖ ≤ 1) →
        (∀ k, ‖Δ k‖ < δ) →
        X i * Z j - X j * Z i = ∑ k, (∑ m, coeff g k m * mon g k m) * Δ k →
        ‖Z j‖ = 1 → ‖X j‖ ≤ 1 → c ≤ ‖X i‖ →
        c ≤ ‖Z i‖ ∧ Z i ≠ 0 := by
  obtain ⟨b,_,hb,_,_,hbnd⟩ := common_finite_bounds hc
    (fun t : G × K × M => ‖coeff t.1 t.2.1 t.2.2‖)
    (fun _ : G × K × M => (1 : ℝ)) (fun _ => zero_lt_one)
  refine ⟨c / (b + 1),div_pos hc (by positivity),?_⟩
  intro g mon Δ X Z i j hmon hΔ heq hZj hXj hXi
  have hcross : ‖X i * Z j - X j * Z i‖ < c := by
    rw [heq]
    apply n7_finite_sum_norm_lt (p := p) Finset.univ _ hc
    intro k _
    have hinner : ‖∑ m, coeff g k m * mon g k m‖ < b + 1 := by
      apply n7_finite_sum_norm_lt (p := p) Finset.univ _ (by positivity)
      intro m _
      rw [norm_mul]
      exact ((mul_le_of_le_one_right (norm_nonneg _) (hmon k m)).trans
        (hbnd (g,k,m)).1).trans_lt (by linarith)
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_right hinner.le (norm_nonneg _)).trans_lt
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < b + 1)).mp (hΔ k)
  have hlower := n7_cross_coordinate_lower (p := p) X Z i j hZj hXj hXi hcross
  exact ⟨hlower,norm_pos_iff.mp (hc.trans_le hlower)⟩

end Q484.PackSeven
