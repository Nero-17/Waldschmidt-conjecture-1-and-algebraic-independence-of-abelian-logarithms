import Q484.HeightFull.PureJetRightReceive
import Q484.CompareFull.MovingHeight
namespace Q484.CompareFull
open Q484.Smooth Q484.Compression Q484.Corners Q484.Upper Q484.HeightGrid
open Q484.Crystal Q484.Readout Q484.General Q484.PositiveSection
open scoped Classical NumberField
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

theorem chosenMovingCoeff {k d m : ℕ} (β : Type) [Fintype β] [DecidableEq β]
    {K I J : Type} [Field K] [NumberField K] [Fintype (Col I J)]
    (e : Fin d → Col I J) (τ : K →ₐ[ℚ] ℂ) {A : ℝ} (hm : 1 ≤ m) (ha : 0 ≤ A) :
    let h₀ := fun j : Fin k → Fin d => pureCoordinates k (direction I J K) (e ∘ j)
    let coeff := movingDirection β h₀
    (∀ c j, τ (coeff c j) = (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d))
      (fullDirectionMatrix β (fun i => τ (h₀ i)))) c j) ∧
    (∀ i j, ((1:ℕ):K)*coeff i j ∈ (integralClosure ℤ K).toSubring) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (coeff i j)‖ ≤ 1) ∧
    (1:ℝ) ≤ (m:ℝ)^A := by
  intro h₀ coeff
  have hd (i : Col I J) : direction I J K i = 0 ∨ direction I J K i = 1 := by
    cases i <;> simp [direction,rawFrame,Matrix.one_apply] <;> tauto
  have hh (j) : h₀ j = 0 ∨ h₀ j = 1 := by
    by_cases h : ∃ i, direction I J K ((e ∘ j) i) = 0
    · obtain ⟨i,hi⟩ := h
      exact .inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    · exact .inr (Finset.prod_eq_one fun i _ => (hd _).resolve_left fun hi => h ⟨i,hi⟩)
  have hv := movingDirectionEntry β h₀ (fun x => x = 0 ∨ x = 1) (.inl rfl) (.inr rfl) hh
  refine ⟨?_,?_,?_,Real.one_le_rpow (by exact_mod_cast hm) ha⟩
  · intro i j
    have h := movingDirection_map β h₀ τ.toRingHom
    rw [movingDirection_complex] at h
    exact congrArg (fun M => M i j) h
  · intro i j
    unfold coeff
    rcases hv i j with h|h <;> simp [h]
  · intro ψ i j
    unfold coeff
    rcases hv i j with h|h <;> simp [h]
#print axioms chosenMovingCoeff
end Q484.CompareFull
