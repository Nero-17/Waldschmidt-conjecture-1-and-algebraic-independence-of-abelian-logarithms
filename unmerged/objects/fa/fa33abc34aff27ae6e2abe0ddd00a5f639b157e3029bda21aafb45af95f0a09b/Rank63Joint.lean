import Q484.HeightFull.ChosenStage
import Q484.HeightFull.MarkProject

namespace Q484.Height
open Q484.HeightGrid Q484.Crystal Q484.Signed Filter
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable {p : ℕ} [Fact p.Prime]

def rank63Batch (row col : J → I) (x : MarkParam I J → ℚ_[p]) : Prop :=
  ∃ (Ω : Matrix (Fin 2) (Fin 2) ℂ) (B : I → Fin 2 → ℂ) (γ : J → ℂ),
    Ω.adjugate.det ≠ 0 ∧
    ChosenBatches row col 1 1 Ω.adjugate (fun i => (twistV Ω B i 0, twistV Ω B i 1)) (-γ) p x

theorem rank63Batch.independent {row col : J → I} {x : MarkParam I J → ℚ_[p]}
    (batch : rank63Batch row col x) : AlgebraicIndependent ℚ (projectMarks x) := by
  obtain ⟨Ω,B,γ,hΩ,data⟩ := batch
  exact marked_independent_of_grids ℚ Ω.adjugate _ (data.grids one_ne_zero hΩ)

theorem rank63Cofinal {row col : J → I} {x : ℕ → MarkParam I J → ℚ_[p]}
    (run : ∀ k : ℕ, 0 < k → ∃ m : ℕ, 0 < m ∧ k ∣ m ∧ rank63Batch row col (x m)) :
    ∀ k : ℕ, 0 < k → ∃ m : ℕ, 0 < m ∧ k ∣ m ∧ AlgebraicIndependent ℚ (projectMarks (x m)) := by
  intro k hk
  obtain ⟨m,hm,d,b⟩ := run k hk
  exact ⟨m,hm,d,b.independent⟩

#print axioms rank63Batch.independent
#print axioms rank63Cofinal
end Q484.Height
