import JQGeoPolynomial
import JPGeoGraphBound
import JQGeoCrossChart
open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.Main
theorem graph_cross_difference_uniform
    {L σ ι : Type*} [NormedField L] [IsUltrametricDist L]
    (s : Finset ι) (P : ι → MvPolynomial σ L)
    {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (z : σ → L) (x y : ι → L),
      (∀ k, ‖z k‖ ≤ 1) → (∀ i ∈ s, ‖x i - y i‖ ≤ δ) →
      ‖∑ i ∈ s, MvPolynomial.eval z (P i) * (x i - y i)‖ < c := by
  obtain ⟨C, hC, hP⟩ := graph_polynomial_family_bound s P
  have hpos : 0 < C + 1 := by linarith
  refine ⟨c / (C + 1), div_pos hc hpos, ?_⟩
  intro z x y hz hxy
  apply lt_of_le_of_lt
    (graph_sum_bound s (fun i => MvPolynomial.eval z (P i))
      (fun i => x i - y i) hC (div_pos hc hpos).le
      (fun i hi => hP i hi z hz) hxy)
  rw [← mul_div_assoc, div_lt_iff₀ hpos]
  nlinarith

theorem corpet_uniform_cross_chart_lower
    {I K L B : Type} [Fintype I] [Field K] [NormedField L] [IsUltrametricDist L]
    {y : Spec (.of L) ⟶ space I K} {x : I → L}
    (hy : Normalized y x)
    (w : B → (Spec (.of L) ⟶ space I K)) (z : B → I → L)
    (hw : ∀ b, Normalized (w b) (z b))
    (ε : B → ℝ) (i : I) {c : ℝ} (hc : 0 < c) (hi : c ≤ ‖x i‖)
    (control : ∀ j, ∃ δ : ℝ, 0 < δ ∧ ∀ b, ε b < δ →
      ‖x i * z b j - x j * z b i‖ < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b, ε b < δ →
      inChart (w b) i ∧ ∀ z' : I → L, Normalized (w b) z' → c ≤ ‖z' i‖ := by
  classical
  choose radius positive small using control
  obtain ⟨j, _, least⟩ := Finset.exists_min_image Finset.univ radius ⟨i, Finset.mem_univ i⟩
  refine ⟨radius j, positive j, fun b hb => ?_⟩
  exact corpet_cross_chart_lower hy (hw b) i hc hi
    (fun k => small k b (hb.trans_le (least k (Finset.mem_univ k))))
end Q484.Main
