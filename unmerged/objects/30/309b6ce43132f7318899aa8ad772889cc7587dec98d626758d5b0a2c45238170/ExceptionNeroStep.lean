import Mathlib
namespace Q484.Crystal
noncomputable section
variable {K : Type} [Field K] {n : ℕ}

def exceptionNeroStepMap (n : ℕ) (K : Type) [Field K] :
    ((Fin (n+1) → K) × (Fin (n+1) → K)) → K × K × (Fin n → K) × (Fin n → K) :=
  fun p => (p.1 0, p.2 (Fin.last n), fun i => p.1 i.succ + p.2 i.castSucc,
    fun i => ((n : K) - i.val) * p.2 i.castSucc - ((i.val : K)+1) * p.1 i.succ)

theorem exceptionNeroStep (hn : (n : K)+1 ≠ 0) :
    Function.Bijective (exceptionNeroStepMap n K) := by
  let g : K × K × (Fin n → K) × (Fin n → K) →
      ((Fin (n+1) → K) × (Fin (n+1) → K)) := fun p =>
    (Fin.cons p.1 (fun i : Fin n => (((n:K)-i.val)*p.2.2.1 i - p.2.2.2 i) / (n+1:K)),
     Fin.snoc (fun i : Fin n => (((i.val:K)+1)*p.2.2.1 i + p.2.2.2 i) / (n+1:K)) p.2.1)
  have hl : Function.LeftInverse g (exceptionNeroStepMap n K) := by
    rintro ⟨x,y⟩
    apply Prod.ext
    · funext i
      cases i using Fin.cases with
      | zero => simp [g,exceptionNeroStepMap]
      | succ i =>
        simp only [g,exceptionNeroStepMap,Fin.cons_succ]
        field_simp
        <;> ring
    · funext i
      cases i using Fin.lastCases with
      | last => simp [g,exceptionNeroStepMap]
      | cast i =>
        simp only [g,exceptionNeroStepMap,Fin.snoc_castSucc]
        field_simp
        <;> ring
  have hr : Function.RightInverse g (exceptionNeroStepMap n K) := by
    rintro ⟨a,b,u,v⟩
    simp only [g,exceptionNeroStepMap,Fin.cons_zero,Fin.snoc_last,Fin.cons_succ,
      Fin.snoc_castSucc,Prod.mk.injEq,true_and]
    constructor <;> funext i <;> field_simp <;> ring
  exact ⟨hl.injective,hr.surjective⟩

#print axioms exceptionNeroStep
end
end Q484.Crystal
