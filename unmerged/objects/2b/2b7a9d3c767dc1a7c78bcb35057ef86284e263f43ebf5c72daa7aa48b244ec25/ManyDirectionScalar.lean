import Q484.General.MovingDirection
import Q484.JointCrystal.ManyArithmeticEntry

namespace Q484.JointCrystal
open Q484.General Q484.Compression Q484.Readout Q484.Crystal Q484.CrystalFull Matrix
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

theorem manyDirectionScalar (β : Type) [Fintype β] [DecidableEq β]
    {σ K : Type} [Field K] [NumberField K] {d k : ℕ} (h : Fin d ≃ Letter σ) :
    let w := movingDirection β (pureCoordinates k (manyDirection σ K ∘ h))
    (∀ τ : K →+* ℂ, ∀ c j, τ (w c j) = expandMatrix (fullSelectionIndices (Fin k) (β × Fin d))
      (fullDirectionMatrix β (pureCoordinates k (manyDirection σ ℂ ∘ h))) c j) ∧
    (∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1) := by
  intro w
  have hp (v : Fin k → Fin d) :
      pureCoordinates k (manyDirection σ K ∘ h) v = 0 ∨
      pureCoordinates k (manyDirection σ K ∘ h) v = 1 := by
    unfold pureCoordinates
    by_cases hz : ∃ i, (manyDirection σ K ∘ h) (v i) = 0
    · obtain ⟨i,hi⟩ := hz
      exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    · right
      apply Finset.prod_eq_one
      intro i _
      have hi := (not_exists.mp hz) i
      simp [manyDirection, Matrix.one_apply] at hi ⊢
      exact hi
  have hw (i j) : w i j = 0 ∨ w i j = 1 := by
    obtain ⟨a,rfl⟩ := (splitCornerEquiv (fullSelectionIndices (Fin k) (β × Fin d))).surjective i
    cases a <;> cases j <;>
      simp only [w,movingDirection,expandMatrixRing,Matrix.submatrix_apply,Equiv.symm_apply_apply,id_eq,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.one_apply,Matrix.zero_apply,fullDirectionMatrixRing,Matrix.of_apply] <;>
      first | exact Or.inl True.intro | (split <;> first | exact hp _ | exact Or.inl rfl | exact Or.inr rfl)
  refine ⟨?_,?_,?_⟩
  · intro τ c j
    have he : (fun v => τ (pureCoordinates k (manyDirection σ K ∘ h) v)) =
        pureCoordinates k (manyDirection σ ℂ ∘ h) := by
      funext v
      simp [pureCoordinates,map_prod,manyDirection,Matrix.one_apply,apply_ite τ]
    have hh := movingDirection_map β (pureCoordinates k (manyDirection σ K ∘ h)) τ
    rw [he,movingDirection_complex] at hh
    exact congrArg (fun A => A c j) hh
  · intro i j
    rcases hw i j with h₀ | h₁
    · simp [h₀]
    · simp [h₁]
  · intro ψ i j
    rcases hw i j with h₀ | h₁
    · simp [h₀]
    · simp [h₁]

#print axioms manyDirectionScalar
end Q484.JointCrystal



