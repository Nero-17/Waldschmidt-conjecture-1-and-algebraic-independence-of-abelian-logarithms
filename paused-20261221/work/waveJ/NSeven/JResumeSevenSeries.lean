import JAENSevenOutputs
open Filter Topology
namespace Q484.AddGauss
theorem resume_seven_series_log_chart {K : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {m n : ℕ}
    (pack : ((Fin n → K) × (Fin n → K)) →ₗᵢ[K] (Fin m → K))
    (F : (Fin n → K) → (Fin n → K) → Fin n → K)
    (a : Fin n → (Fin m → ℕ) → K)
    (R : ℝ) (hR : 0 < R)
    (hsum : ∀ j, Summable (fun k : Fin m → ℕ => ‖a j k‖ * R ^ (∑ i, k i)))
    (hs : ∀ j u v, ‖u‖ ≤ R → ‖v‖ ≤ R →
      HasSum (fun k : {k : Fin m → ℕ // 2 ≤ ∑ i, k i} =>
        a j k.val * ∏ i, pack (u,v) i ^ k.val i) ((F u v - (u + v)) j))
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
  let B := ∑ j : Fin n, ∑' k : Fin m → ℕ, ‖a j k‖ * R ^ (∑ i, k i)
  have nonneg (j : Fin n) : 0 ≤ ∑' k : Fin m → ℕ, ‖a j k‖ * R ^ (∑ i, k i) :=
    tsum_nonneg fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => nonneg j
  have ha : ∀ j k, ‖a j k‖ * R ^ (∑ i, k i) ≤ B := by
    intro j k
    have hk := (hsum j).sum_le_tsum ({k} : Finset (Fin m → ℕ)) (fun l _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _))
    rw [Finset.sum_singleton] at hk
    exact hk.trans
      (Finset.single_le_sum (f := fun i : Fin n =>
        ∑' l : Fin m → ℕ, ‖a i l‖ * R ^ (∑ t, l t)) (fun i _ => nonneg i) (Finset.mem_univ j))
  exact ⟨B, hB, ha, jaeNSeven_series_log_chart pack F a B R hB hR ha hs p hp0 hp h0 comm assoc⟩
end Q484.AddGauss
