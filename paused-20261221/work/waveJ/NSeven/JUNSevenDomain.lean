import JTNSevenDomain
open Filter Topology
namespace Q484.Main
variable {L V : Type*} [NontriviallyNormedField L] [NormedAddCommGroup V] [NormedSpace L V] [IsUltrametricDist V] {f : V → V} {q : L} {C r : ℝ}

theorem juNSeven_normalized_cauchy (hC : 0 ≤ C) (hr : C * r < ‖q‖) (hq : ‖q‖ < 1) (hf : ∀ z, ‖z‖ ≤ r → ‖f z - q • z‖ ≤ C * ‖z‖ ^ 2) {z : V} (hz : ‖z‖ ≤ r) :
    CauchySeq (fun n : ℕ => (q ^ n)⁻¹ • f^[n] z) := by
  have hs : Summable (fun n : ℕ => C / ‖q‖ * ‖q‖ ^ n * ‖z‖ ^ 2) :=
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (C / ‖q‖)).mul_right (‖z‖ ^ 2)
  refine cauchySeq_of_summable_dist ?_
  refine Summable.of_nonneg_of_le (fun _ => dist_nonneg) ?_ hs
  intro n
  rw [dist_comm, dist_eq_norm]
  exact jtNSeven_normalized_step hC hr hq hf hz n

theorem juNSeven_normalized_limit [CompleteSpace V] (hC : 0 ≤ C) (hr : C * r < ‖q‖) (hq : ‖q‖ < 1) (hf : ∀ z, ‖z‖ ≤ r → ‖f z - q • z‖ ≤ C * ‖z‖ ^ 2) {z : V} (hz : ‖z‖ ≤ r) :
    ∃ y : V, Tendsto (fun n : ℕ => (q ^ n)⁻¹ • f^[n] z) atTop (𝓝 y) :=
  cauchySeq_tendsto_of_complete (juNSeven_normalized_cauchy hC hr hq hf hz)
end Q484.Main
