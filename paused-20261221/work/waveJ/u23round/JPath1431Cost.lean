import Q484.Smooth.IdealNorm
import Q484.Local.MaximalDen
namespace Q484.TraceFull
open NumberField Q484.Local Q484.Smooth
open scoped NumberField Classical
variable {F α β I : Type} [Field F] [NumberField F]

theorem path1431_cost (den : α → Ideal (𝓞 F)) (s : Finset α)
    (paths : I → Finset β) (length : β → ℕ) (x : I → (p : β) → Fin (length p) → F)
    (L : ℕ) (d a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hne : ∀ r ∈ s, den r ≠ ⊥)
    (hd : ∀ r ∈ s, normalizedLogNorm (den r) ≤ d * Real.log 2)
    (hk : ∀ i, ((paths i).card : ℝ) ≤ (2 : ℝ) ^ a)
    (hlen : ∀ i, ∀ p ∈ paths i, length p ≤ L)
    (hf : ∀ i, ∀ p ∈ paths i, ∀ k, ∃ r ∈ s, IdealClears (den r) (x i p k))
    (hx : ∀ i, ∀ p ∈ paths i, ∀ k, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (x i p k)‖ ≤ (2 : ℝ) ^ h) :
    let M := fun i => ∑ p ∈ paths i, ∏ k, x i p k
    let D := maximalDen M
    D ≠ ⊥ ∧ (∀ i, IdealClears D (M i)) ∧
      normalizedLogNorm D / Real.log 2 ≤ (L : ℝ) * s.card * d ∧
      ∀ (σ : F →ₐ[ℚ] ℂ) i, normalizedLogNorm D / Real.log 2 +
        Real.logb 2 (max 1 ‖σ (M i)‖) ≤ (L : ℝ) * s.card * d + (a + (L : ℝ) * h) := by
  intro M D
  have hprod : (∏ r ∈ s, den r) ^ L ≠ ⊥ := by
    change (∏ r ∈ s, den r) ^ L ≠ 0
    exact pow_ne_zero L (Finset.prod_ne_zero_iff.mpr hne)
  have hc : ∀ i, IdealClears ((∏ r ∈ s, den r) ^ L) (M i) :=
    fun i => idealClearsPaths den s (paths i) length (x i) L (hlen i) (hf i)
  have hd' : normalizedLogNorm D / Real.log 2 ≤ (L : ℝ) * s.card * d := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
    refine (maximalDen_logNorm_le hprod hc).trans ?_
    rw [normalizedLogNorm_prod_pow den s L hne]
    calc
      _ ≤ (L : ℝ) * ∑ _r ∈ s, d * Real.log 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hd) (Nat.cast_nonneg L)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  refine ⟨maximalDen_ne_bot hprod hc, maximalDen_clears M, hd', ?_⟩
  intro σ i
  apply add_le_add hd'
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).2
  refine max_le (Real.one_le_rpow (by norm_num) (by positivity)) ?_
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_comm (L : ℝ) h,
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  dsimp only [M]
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ paths i, ((2 : ℝ) ^ h) ^ L := by
      apply Finset.sum_le_sum
      intro p hp
      rw [map_prod, norm_prod]
      calc
        _ ≤ ∏ _k : Fin (length p), (2 : ℝ) ^ h :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => hx i p hp k σ)
        _ = ((2 : ℝ) ^ h) ^ length p := by simp
        _ ≤ _ := pow_le_pow_right₀ (Real.one_le_rpow (by norm_num) hh) (hlen i p hp)
    _ = ((paths i).card : ℝ) * ((2 : ℝ) ^ h) ^ L := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hk i) (by positivity)
end Q484.TraceFull
