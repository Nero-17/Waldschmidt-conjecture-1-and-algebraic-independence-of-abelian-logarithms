import Q484.SignedFull.SingleStageSelect24
namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Stopping
open scoped Classical
theorem singleStageDrop24 {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]
    [Fintype (SingleCol I J)] [DecidableEq (SingleCol I J)] {k : ℕ}
    {h : (Fin k → SingleCol I J) → ℂ}
    {H : ℕ → ℤ} {ε : ℕ → ℝ} {j i : ℕ}
    (hi : i < j) (hc : 1 ≤ H i) (hp : 0 < ε i)
    {K : Type} [Field K] (φ : ((Fin k → Col I J) → K) →ₗ[K] K) :
    let V := equationSpace K (stageForms (symmetryForms (Col I J) k) (diagonalTensor ℂ k h) H ε j)
    let W := equationSpace K (stageForms (symmetryForms (SingleCol I J) k) h H ε j)
    V ⊓ LinearMap.ker φ < V →
    W ⊓ LinearMap.ker (φ.comp (diagonalTensor K k)) < W ∧
    ∀ x ∈ V ⊓ LinearMap.ker φ, selectTensor K k x ∈ W ⊓ LinearMap.ker (φ.comp (diagonalTensor K k)) := by
  intro V W drop
  have sel {x} (hx : x ∈ V) : selectTensor K k x ∈ W := by
    have eq : (fun a => diagonalTensor ℂ k h (selectCol ∘ a)) = h :=
      select_diagonalTensor ℂ k h
    have mem := stageSelect24 selectCol collapseCol collapse_select hx
    rw [eq] at mem
    exact mem
  constructor
  · refine lt_of_le_not_ge inf_le_left ?_
    intro le
    apply drop.not_ge
    intro x hx
    refine ⟨hx,?_⟩
    have he := (le (sel hx)).2
    change φ (diagonalTensor K k (selectTensor K k x)) = 0 at he
    rw [singleStageDiagonal24 hi hc hp hx] at he
    exact he
  · intro x hx
    refine ⟨sel hx.1,?_⟩
    change φ (diagonalTensor K k (selectTensor K k x)) = 0
    rw [singleStageDiagonal24 hi hc hp hx.1]
    exact hx.2
#print axioms singleStageDrop24
end Q484.Height
