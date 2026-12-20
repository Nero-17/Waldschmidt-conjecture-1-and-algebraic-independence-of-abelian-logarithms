import Q484.SignedFull.SingleStageSelect24
namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Stopping
open scoped Classical
theorem singleStageTwo24 {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]
    [Fintype (SingleCol I J)] [DecidableEq (SingleCol I J)] {k : ℕ}
    {h : (Fin k → SingleCol I J) → ℂ}
    {H : ℕ → ℤ} {ε : ℕ → ℝ} {j : ℕ}
    (hc : 1 ≤ H j) (hp : 0 < ε j)
    {K : Type} [Field K] :
    let V := equationSpace K (stageForms (symmetryForms (Col I J) k) (diagonalTensor ℂ k h) H ε j)
    let W := equationSpace K (stageForms (symmetryForms (SingleCol I J) k) h H ε j)
    equationSpace K (stageForms (symmetryForms (Col I J) k) (diagonalTensor ℂ k h) H ε (j+1)) = V →
    2 ≤ Module.finrank K V → 2 ≤ Module.finrank K W := by
  intro V W stop hd
  have diag {x} (hx : x ∈ V) : diagonalTensor K k (selectTensor K k x) = x := by
    rw [← stop] at hx
    exact singleStageDiagonal24 (Nat.lt_succ_self j) hc hp hx
  have sel {x} (hx : x ∈ V) : selectTensor K k x ∈ W := by
    have eq : (fun a => diagonalTensor ℂ k h (selectCol ∘ a)) = h :=
      select_diagonalTensor ℂ k h
    have mem := stageSelect24 selectCol collapseCol collapse_select hx
    rw [eq] at mem
    exact mem
  let f : V →ₗ[K] W := ((selectTensor K k).comp V.subtype).codRestrict W
    (fun x => sel x.property)
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have eq : selectTensor K k x.val = selectTensor K k y.val := congrArg Subtype.val hxy
    exact (diag x.property).symm.trans ((congrArg (diagonalTensor K k) eq).trans (diag y.property))
  exact hd.trans (LinearMap.finrank_le_finrank_of_injective hinj)
#print axioms singleStageTwo24
end Q484.Height
