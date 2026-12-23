import JMapBridgeN6RellichApproximation

namespace Q484.PackSeven
open Filter
open scoped InnerProductSpace
set_option maxHeartbeats 2400000

variable {U E H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

/- N6Kodaira, TeX 854. At the approx argument of n6RellichApproximation
   use the second conclusion with the original core E, derivative D and
   embedding ι. Supply b from the actual spectral or coordinate system,
   w from its energy weights, hw and growth from that spectrum, and C,
   summable and energy from the geometric graph norm estimate. These
   identifications and estimates remain to be checked on the actual core. -/
theorem n6GraphEnergyTail (D : E →ₗ[ℝ] H) (ι : E →ₗᵢ[ℝ] U)
    (b : HilbertBasis ℕ ℝ U) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (growth : Tendsto w atTop atTop) (C : ℝ)
    (summable : ∀ u : E, Summable (fun n => w n * ‖⟪b n,ι u⟫_ℝ‖ ^ 2))
    (energy : ∀ u : E, (∑' n, w n * ‖⟪b n,ι u⟫_ℝ‖ ^ 2) ≤
      C * (‖u‖ + ‖D u‖)^2) :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ u : E,
      ‖ι u - ∑ n ∈ Finset.range N, ⟪b n,ι u⟫_ℝ • b n‖ ≤ ε * (‖u‖ + ‖D u‖)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (L : Submodule ℝ U) (F : E → U),
      FiniteDimensional ℝ L ∧ (∀ u, F u ∈ L) ∧
      ∀ u, ‖ι u - F u‖ ≤ ε * (‖u‖ + ‖D u‖)) := by
  have tail : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ u : E,
      ‖ι u - ∑ n ∈ Finset.range N, ⟪b n,ι u⟫_ℝ • b n‖ ≤ ε * (‖u‖ + ‖D u‖) := by
    intro ε hε
    let L := max C 1
    have pos : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (growth.eventually (eventually_ge_atTop (L / ε^2)))
    refine ⟨N,?_⟩
    intro u
    let a := fun n => ⟪b n,ι u⟫_ℝ
    let r := ι u - ∑ n ∈ Finset.range N, a n • b n
    have point (n : ℕ) :
        L * (⟪r,b n⟫_ℝ * ⟪b n,r⟫_ℝ) ≤ ε^2 * (w n * ‖a n‖^2) := by
      rw [real_inner_comm (b n) r]
      by_cases hn : n ∈ Finset.range N
      · have zero : ⟪b n,r⟫_ℝ = 0 := by
          unfold r
          rw [inner_sub_right, b.orthonormal.inner_right_sum a hn]
          exact sub_self _
        rw [zero,zero_mul,mul_zero]
        exact mul_nonneg (sq_nonneg _) (mul_nonneg (hw n) (sq_nonneg _))
      · have same : ⟪b n,r⟫_ℝ = a n := by
          unfold r
          simp [inner_sub_right,inner_sum,inner_smul_right,
            orthonormal_iff_ite.mp b.orthonormal,hn,a]
        have large : L ≤ ε^2 * w n := by
          rw [mul_comm]
          exact (div_le_iff₀ (by positivity : 0 < ε^2)).mp
            (hN n (le_of_not_gt (fun h => hn (Finset.mem_range.mpr h))))
        rw [same,Real.norm_eq_abs,sq_abs,← pow_two,← mul_assoc]
        exact mul_le_mul_of_nonneg_right large (sq_nonneg _)
    have bound := hasSum_le point ((b.hasSum_inner_mul_inner r r).mul_left L)
      ((summable u).hasSum.mul_left (ε^2))
    rw [real_inner_self_eq_norm_sq] at bound
    change ‖r‖ ≤ ε * (‖u‖ + ‖D u‖)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    apply (mul_le_mul_iff_right₀ pos).mp
    calc
      _ ≤ _ := bound
      _ ≤ ε^2 * (L * (‖u‖ + ‖D u‖)^2) := mul_le_mul_of_nonneg_left
        ((energy u).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (sq_nonneg _)))
        (sq_nonneg _)
      _ = _ := by ring
  refine ⟨tail,?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := tail ε hε
  let S := b '' (↑(Finset.range N) : Set ℕ)
  let L := Submodule.span ℝ S
  refine ⟨L,fun u => ∑ n ∈ Finset.range N, ⟪b n,ι u⟫_ℝ • b n,
    FiniteDimensional.span_of_finite ℝ ((Finset.range N).finite_toSet.image b),?_,hN⟩
  intro u
  exact L.sum_mem fun n hn => L.smul_mem _ (Submodule.subset_span
    (show b n ∈ S from ⟨n,hn,rfl⟩))

#print axioms n6GraphEnergyTail
end Q484.PackSeven
