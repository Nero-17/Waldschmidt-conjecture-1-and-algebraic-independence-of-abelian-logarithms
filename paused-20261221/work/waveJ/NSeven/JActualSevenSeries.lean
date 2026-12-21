import JResumeSevenActualSeries
open Filter Topology
namespace Q484.AddGauss
theorem actual_seven_split_log_chart {K : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {m n : ℕ}
    (pack : ((Fin n → K) × (Fin n → K)) →ₗᵢ[K] (Fin m → K))
    (F : (Fin n → K) → (Fin n → K) → Fin n → K)
    (a : Fin n → (Fin m → ℕ) → K)
    (R : ℝ) (hR : 0 < R)
    (q : K) (hq : ‖q‖ = R)
    (ρ : ℝ) (hρ : R < ρ)
    (absolute : ∀ j, ∀ z : Fin m → K, ‖z‖ < ρ →
      Summable (fun k : Fin m → ℕ => ‖a j k * ∏ i, z i ^ k i‖))
    (left : Finset (Fin m))
    (pureLeft : ∀ j k, (∀ i ∈ left, k i = 0) → a j k = 0)
    (pureRight : ∀ j k, (∀ i ∉ left, k i = 0) → a j k = 0)
    (expansion : ∀ j u v, ‖u‖ ≤ R → ‖v‖ ≤ R →
      HasSum (fun k : Fin m → ℕ => a j k * ∏ i, pack (u,v) i ^ k i)
        ((F u v - (u + v)) j))
    (p : ℕ) (hp0 : 0 < ‖(p : K)‖) (hp : ‖(p : K)‖ < 1)
    (h0 : F 0 0 = 0)
    (comm : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → F x y = F y x)
    (assoc : ∀ x y z, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖z‖ ≤ R → F (F x y) z = F x (F y z)) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ j k, ‖a j k‖ * R ^ (∑ i, k i) ≤ B) ∧ ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ B / R ^ 2 * r < ‖(p : K)‖ ∧
    ∃ g : (Fin n → K) → (Fin n → K), g 0 = 0 ∧ (∀ x, ‖x‖ ≤ r → Tendsto (fun k : ℕ => ((p : K) ^ k)⁻¹ •
      (fun z => n7_recursive_multiple F z p)^[k] x) atTop (𝓝 (g x))) ∧
      (∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → g (F x y) = g x + g y) ∧
      (∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖g x - g y‖ = ‖x - y‖) ∧
      HasStrictFDerivAt g (ContinuousLinearMap.id K (Fin n → K)) 0 ∧
      ∃ e : (Fin n → K) → (Fin n → K), HasStrictFDerivAt e (ContinuousLinearMap.id K (Fin n → K)) 0 ∧
        (∀ᶠ x in 𝓝 (0 : (Fin n → K)), e (g x) = x) ∧ (∀ᶠ y in 𝓝 (0 : (Fin n → K)), g (e y) = y) := by
  classical
  refine resume_seven_actual_log_chart pack F a R hR q hq ?_ ?_ expansion p hp0 hp h0 comm assoc
  · intro j
    apply absolute j (fun _ => q)
    exact ((pi_norm_le_iff_of_nonneg hR.le).2 (fun _ => hq.le)).trans_lt hρ
  · intro j k hk
    by_cases hl : ∀ i ∈ left, k i = 0
    · exact pureLeft j k hl
    by_cases hr : ∀ i ∉ left, k i = 0
    · exact pureRight j k hr
    push_neg at hl hr
    obtain ⟨i, hi, hki⟩ := hl
    obtain ⟨l, hl, hkl⟩ := hr
    have hne : i ≠ l := fun h => hl (h ▸ hi)
    have hpair : ∑ t ∈ ({i,l} : Finset (Fin m)), k t ≤ ∑ t, k t :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_pair hne] at hpair
    omega
end Q484.AddGauss
