import Q484.HeightFull.Rank61SingleMatrix
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Matrix
open scoped Classical
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype (Col I J)] [DecidableEq (Col I J)]
set_option maxHeartbeats 1600000

theorem rank61SelectedIncrement (row col : J → I) (z : MarkParam I J → ℂ)
    (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0) (s : ℂ) :
    let M := s • markedIncrementMatrix row col z n hn Ω U hτ
    ∀ i j, M (selectCol i) j = if selectCol (collapseCol j) = j then
      singleMatrix M i (collapseCol j) else 0 := by
  intro M i j
  have keep (x : Col I J → ℂ) :
      (M *ᵥ x) ∘ selectCol = singleMatrix M *ᵥ (x ∘ selectCol) := by
    rw [singleMatrix_apply]
    unfold M markedIncrementMatrix
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec]
    funext t
    rcases t with (⟨⟩ | ((⟨i,a⟩ | j) | ⟨a,b⟩)) <;> rfl
  have hh := congrFun (keep (Pi.single j 1)) i
  have eq : ((Pi.single j (1:ℂ) : Col I J → ℂ) ∘ selectCol) =
      if selectCol (collapseCol j) = j then Pi.single (collapseCol j) 1 else 0 := by
    funext a
    by_cases hj : selectCol (collapseCol j) = j
    · rw [if_pos hj]
      have he : selectCol a = j ↔ a = collapseCol j :=
        ⟨fun h => by rw [← h,collapse_select], fun h => by rw [h,hj]⟩
      simp [Pi.single_apply,Function.comp_apply,he]
    · rw [if_neg hj]
      have ne : selectCol a ≠ j := fun h => hj (by rw [← h,collapse_select])
      simp [Pi.single_apply,Function.comp_apply,ne]
  rw [eq] at hh
  split_ifs at hh ⊢ <;> simpa [Function.comp_apply,Matrix.mulVec,dotProduct,Pi.single_apply] using hh

#print axioms rank61SelectedIncrement
end Q484.HeightGrid