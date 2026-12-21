import Q484.TraceFull.Joint
import Q484.Criterion.CommonDenominator
import Q484.Criterion.ConjugatePlaces

namespace Q484.TraceFull
open NumberField Q484.Local Q484.Smooth Q484.AddChange Q484.Criterion
open scoped NumberField

variable {F I U V : Type} [Field F] [NumberField F]

theorem allSamplePowers [Fintype I] [Fintype U] [Fintype V]
    (M : I → Matrix U V F) :
    ∃ a : 𝓞 F, a ≠ 0 ∧ ∀ t : ℕ, a ^ t ≠ 0 ∧
      ∀ i (r : Fin t → U) (s : Fin t → V), ∃ z : 𝓞 F,
        algebraMap (𝓞 F) F (a ^ t) * (∏ k, M i (r k) (s k)) =
          algebraMap (𝓞 F) F z := by
  obtain ⟨a, ha, clear⟩ := common_denominator
    (fun p : I × U × V => M p.1 p.2.1 p.2.2)
  refine ⟨a, ha, fun t => ⟨pow_ne_zero t ha, ?_⟩⟩
  intro i r s
  choose z hz using clear
  refine ⟨∏ k, z (i, r k, s k), ?_⟩
  rw [map_prod, map_pow]
  simp_rw [← hz]
  rw [Finset.prod_mul_distrib]
  simp

theorem jointSampleGlobal [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    (σ₀ : F →ₐ[ℚ] ℂ) (M : I → Matrix U V F) (G : I → Ideal (𝓞 F))
    (hne : ∀ i, G i ≠ ⊥) (clear : ∀ i r s, IdealClears (G i) (M i r s))
    (H : ℝ) (height : ∀ i (σ : F →ₐ[ℚ] ℂ) r s,
      normalizedLogNorm (G i) / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (M i r s)‖) ≤ H) :
    ∀ i, normalizedLogNorm (G i) / Real.log 2 ≤ H ∧
      jointEnvelope (fun z => ∃ r s, M i r s = z) (H * Real.log 2) ∧
      ∀ σ : F →ₐ[ℚ] ℂ,
        ‖(WithLp.toLp 2 (fun j : U × V => σ (M i j.1 j.2)) :
          EuclideanSpace ℂ (U × V))‖ ≤ Real.sqrt (Fintype.card (U × V)) * (2 : ℝ)^H := by
  intro i
  obtain ⟨r⟩ := ‹Nonempty U›
  obtain ⟨s⟩ := ‹Nonempty V›
  have hn : 0 ≤ Real.logb 2 (max 1 ‖σ₀ (M i r s)‖) := by
    rw [Real.logb]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _))
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hh : normalizedLogNorm (G i) / Real.log 2 ≤ H :=
    (le_add_of_nonneg_right hn).trans (height i σ₀ r s)
  exact ⟨hh, joint_sample (M i) (G i) (hne i) (clear i) H (height i) hh
    (fun σ => WithLp.toLp 2 (fun j : U × V => σ (M i j.1 j.2))) (fun _ _ _ => rfl)⟩

theorem conjugateSamplePrecision [Fintype I] (σ : F →ₐ[ℚ] ℂ) (x : I → F)
    (Y : I → ℂ) (ε : ℝ) (h : (∑ i, ‖σ (x i) - Y i‖ ^ 2) ≤ ε ^ 2) :
    (∑ i, ‖conjEmbedding σ (x i) - star (Y i)‖ ^ 2) ≤ ε ^ 2 := by
  simpa only [conjEmbedding_apply, ← star_sub, norm_star] using h

end Q484.TraceFull
