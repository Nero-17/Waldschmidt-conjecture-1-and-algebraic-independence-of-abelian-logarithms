import Q484.Readout.JetSample

namespace Q484.CompareFull
open Q484.Main Q484.Readout Q484.Criterion

private theorem mixedDirection {I : Type} [DecidableEq I] (F : Type) [Field F]
    (j : Letter I) :
    (jetDirection I F j = 0 ∧ jetDirection I ℂ j = 0) ∨
    (jetDirection I F j = 1 ∧ jetDirection I ℂ j = 1) := by
  rcases j with (_ | i | ij)
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · change ((1 : Matrix I I F) ij.1 ij.2 = 0 ∧ (1 : Matrix I I ℂ) ij.1 ij.2 = 0) ∨
      ((1 : Matrix I I F) ij.1 ij.2 = 1 ∧ (1 : Matrix I I ℂ) ij.1 ij.2 = 1)
    by_cases h : ij.1 = ij.2 <;> simp [Matrix.one_apply, h]

theorem mixedOrigin {I : Type} [DecidableEq I] {d : ℕ} (index : Fin d ≃ Letter I)
    (F : Type) [Field F] [NumberField F] (k : ℕ) :
    let h₀ := fun i : Fin k → Fin d => ∏ a, jetDirection I F (index (i a))
    (∀ i, (1:F)*h₀ i ∈ (integralClosure ℤ F).toSubring) ∧
    (∀ (ψ : F →+* ℂ) i, ‖ψ (h₀ i)‖ ≤ 1) ∧
    (∀ (ψ : F →+* ℂ) i, ψ (h₀ i) = ∏ a, jetDirection I ℂ (index (i a))) := by
  intro h₀
  have he (ψ : F →+* ℂ) (i : Fin k → Fin d) :
      ψ (h₀ i) = ∏ a, jetDirection I ℂ (index (i a)) := by
    unfold h₀
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rcases mixedDirection F (index (i a)) with ⟨hf,hc⟩ | ⟨hf,hc⟩ <;> simp [hf,hc]
  refine ⟨?_, ?_, he⟩
  · intro i
    rw [one_mul]
    unfold h₀
    refine Subring.prod_mem _ fun a _ => ?_
    rcases mixedDirection F (index (i a)) with ⟨hf,_⟩ | ⟨hf,_⟩ <;> simp [hf]
  · intro ψ i
    rw [he]
    by_cases hz : ∃ a, jetDirection I ℂ (index (i a)) = 0
    · obtain ⟨a,ha⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ a) ha]
      simp
    · have ho (a : Fin k) : jetDirection I ℂ (index (i a)) = 1 := by
        rcases mixedDirection F (index (i a)) with ⟨_,hc⟩ | ⟨_,hc⟩
        · exact False.elim (hz ⟨a,hc⟩)
        · exact hc
      simp [ho]

end Q484.CompareFull
