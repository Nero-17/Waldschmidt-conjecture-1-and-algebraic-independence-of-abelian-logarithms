import Q484.TraceFull.Joint

namespace Q484.Trace25
open NumberField Q484.Local Q484.Smooth Q484.AddChange Q484.Criterion
open scoped NumberField

theorem commonSamples {F U V W : Type} [Field F] [NumberField F]
    [Fintype U] [Fintype V] [Fintype W]
    (M : W → Matrix U V F) (G : W → Ideal (𝓞 F)) (hn : ∀ w, G w ≠ ⊥)
    (clear : ∀ w i j, IdealClears (G w) (M w i j)) (H : ℝ)
    (h : ∀ w (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm (G w) / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (M w i j)‖) ≤ H)
    (hH : ∀ w, normalizedLogNorm (G w) / Real.log 2 ≤ H)
    (X : W → (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (U × V))
    (hx : ∀ w σ i j, X w σ (i,j) = σ (M w i j)) :
    ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ ∀ w,
      (∀ i j, IdealClears D (M w i j)) ∧
      jointEnvelope (fun z => ∃ i j, M w i j = z) (H * Real.log 2) ∧
      ∀ σ, ‖X w σ‖ ≤ Real.sqrt (Fintype.card (U × V)) * (2 : ℝ)^H := by
  classical
  refine ⟨∏ w, G w, ?_, fun w => ⟨?_, Q484.TraceFull.joint_sample
    (M w) (G w) (hn w) (clear w) H (h w) (hH w) (X w) (hx w)⟩⟩
  · change (∏ w, G w) ≠ 0
    exact Finset.prod_ne_zero_iff.mpr fun w _ => hn w
  · intro i j
    apply (clear w i j).restrict
    rw [← Finset.mul_prod_erase _ G (Finset.mem_univ w)]
    exact Ideal.mul_le_left

end Q484.Trace25
