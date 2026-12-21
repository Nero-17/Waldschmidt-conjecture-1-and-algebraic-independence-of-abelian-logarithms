import JUNSevenDomain
open Filter Topology
namespace Q484.Main
variable {L V : Type*} [NontriviallyNormedField L] [NormedAddCommGroup V] [NormedSpace L V] [IsUltrametricDist V] {f : V → V} {q : L} {C r : ℝ}

theorem jvNSeven_normalized_scale [CompleteSpace V] (hC : 0 ≤ C) (hr : C * r < ‖q‖) (hq : ‖q‖ < 1) (hf : ∀ z, ‖z‖ ≤ r → ‖f z - q • z‖ ≤ C * ‖z‖ ^ 2) {z : V} (hz : ‖z‖ ≤ r) :
    ∃ y : V, Tendsto (fun n : ℕ => (q ^ n)⁻¹ • f^[n] z) atTop (𝓝 y) ∧
    Tendsto (fun n : ℕ => (q ^ n)⁻¹ • f^[n] (f z)) atTop (𝓝 (q • y)) := by
  obtain ⟨y,hy⟩ := juNSeven_normalized_limit hC hr hq hf hz
  refine ⟨y,hy,?_⟩
  have hn : q ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (mul_nonneg hC ((norm_nonneg z).trans hz)) hr)
  have hs := (hy.comp (tendsto_add_atTop_nat 1)).const_smul q
  apply hs.congr'
  filter_upwards with n
  change q • ((q ^ (n+1))⁻¹ • f^[n+1] z) = (q ^ n)⁻¹ • f^[n] (f z)
  rw [smul_smul, pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, Function.iterate_succ_apply]
end Q484.Main
