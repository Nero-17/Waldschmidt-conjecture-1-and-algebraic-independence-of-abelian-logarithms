import JAENSevenRadius
import JZNSevenOutputs
open Filter Topology
namespace Q484.AddGauss
theorem jaeNSeven_series_log_chart {K : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {m n : ℕ}
    (pack : ((Fin n → K) × (Fin n → K)) →ₗᵢ[K] (Fin m → K))
    (F : (Fin n → K) → (Fin n → K) → Fin n → K)
    (a : Fin n → (Fin m → ℕ) → K)
    (B R : ℝ) (hB : 0 ≤ B) (hR : 0 < R)
    (ha : ∀ j k, ‖a j k‖ * R ^ (∑ i, k i) ≤ B)
    (hs : ∀ j u v, ‖u‖ ≤ R → ‖v‖ ≤ R →
      HasSum (fun k : {k : Fin m → ℕ // 2 ≤ ∑ i, k i} =>
        a j k.val * ∏ i, pack (u,v) i ^ k.val i) ((F u v - (u + v)) j))
    (p : ℕ) (hp0 : 0 < ‖(p : K)‖) (hp : ‖(p : K)‖ < 1)
    (h0 : F 0 0 = 0)
    (comm : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → F x y = F y x)
    (assoc : ∀ x y z, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖z‖ ≤ R → F (F x y) z = F x (F y z)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ B / R ^ 2 * r < ‖(p : K)‖ ∧
    ∃ g : (Fin n → K) → (Fin n → K), g 0 = 0 ∧ (∀ x, ‖x‖ ≤ r → Tendsto (fun k : ℕ => ((p : K) ^ k)⁻¹ •
      (fun z => n7_recursive_multiple F z p)^[k] x) atTop (𝓝 (g x))) ∧
      (∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → g (F x y) = g x + g y) ∧
      (∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖g x - g y‖ = ‖x - y‖) ∧
      HasStrictFDerivAt g (ContinuousLinearMap.id K (Fin n → K)) 0 ∧
      ∃ e : (Fin n → K) → (Fin n → K), HasStrictFDerivAt e (ContinuousLinearMap.id K (Fin n → K)) 0 ∧
        (∀ᶠ x in 𝓝 (0 : (Fin n → K)), e (g x) = x) ∧ (∀ᶠ y in 𝓝 (0 : (Fin n → K)), g (e y) = y) := by
  have hC := div_nonneg hB (sq_nonneg R)
  have hd : 0 < B / R ^ 2 + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  let r := min R (‖(p : K)‖ / (B / R ^ 2 + 1))
  have hr : 0 < r := lt_min hR (div_pos hp0 hd)
  have hle : r ≤ R := min_le_left _ _
  have hsmall : B / R ^ 2 * r < ‖(p : K)‖ := by
    have h : r * (B / R ^ 2 + 1) ≤ ‖(p : K)‖ :=
      (le_div_iff₀ hd).mp (min_le_right _ _)
    rw [mul_add, mul_one, mul_comm r] at h
    exact (lt_add_of_pos_right _ hr).trans_le h
  refine ⟨r,hr,hle,hsmall,jzNSeven_log_chart (L := K) F p _ r hC hsmall hr hp h0 ?_ ?_ ?_⟩
  · intro u v x y hu hv hx hy
    exact jaeNSeven_group_series pack F a B R hB hR ha hs u v x y
      (hu.trans hle) (hv.trans hle) (hx.trans hle) (hy.trans hle)
  · exact fun x y hx hy => comm x y (hx.trans hle) (hy.trans hle)
  · exact fun x y z hx hy hz => assoc x y z (hx.trans hle) (hy.trans hle) (hz.trans hle)
end Q484.AddGauss
