import JActualSevenSeries
open Filter Topology
namespace Q484.AddGauss
theorem actual_seven_mixed_log_chart {K : Type*} [NontriviallyNormedField K]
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
    (mixed : ∀ j k, a j k ≠ 0 → ∃ i ∈ left, ∃ l ∉ left, k i ≠ 0 ∧ k l ≠ 0)
    (eval : ∀ j u v, ‖u‖ < ρ → ‖v‖ < ρ → (F u v - (u + v)) j =
      ∑' k : Fin m → ℕ, a j k * ∏ i, pack (u,v) i ^ k i)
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
  refine actual_seven_split_log_chart pack F a R hR q hq ρ hρ absolute left ?_ ?_ ?_
    p hp0 hp h0 comm assoc
  · intro j k hk
    by_contra h
    obtain ⟨i, hi, l, hl, hn, _⟩ := mixed j k h
    exact hn (hk i hi)
  · intro j k hk
    by_contra h
    obtain ⟨i, hi, l, hl, _, hn⟩ := mixed j k h
    exact hn (hk l hl)
  · intro j u v hu hv
    have hpv : ‖pack (u,v)‖ < ρ := by
      rw [pack.norm_map, Prod.norm_def]
      exact (max_le hu hv).trans_lt hρ
    rw [eval j u v (hu.trans_lt hρ) (hv.trans_lt hρ)]
    exact (absolute j (pack (u,v)) hpv).of_norm.hasSum
end Q484.AddGauss
