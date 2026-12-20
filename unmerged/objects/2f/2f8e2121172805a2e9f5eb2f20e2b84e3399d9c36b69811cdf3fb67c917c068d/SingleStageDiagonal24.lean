import Q484.HeightFull.Rank61SingleStage
namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Stopping
open scoped Classical
theorem stage_equal_coordinates24 {ι : Type} [Fintype ι] {S : Set (ι → ℤ)}
    {h : ι → ℂ} {H : ℕ → ℤ} {ε : ℕ → ℝ} {j i : ℕ}
    (hi : i < j) (hc : 1 ≤ H i) (hp : 0 < ε i)
    {K : Type} [Field K] {x : ι → K} (hx : x ∈ equationSpace K (stageForms S h H ε j))
    (a b : ι) (he : h a = h b) : x a = x b := by
  let f := fun t : ι => (if a = t then (1:ℤ) else 0) - (if b = t then 1 else 0)
  have ev (L : Type) [Field L] (y : ι → L) : integralForm L f y = y a - y b := by
    simp [integralForm, f, sub_mul, Finset.sum_sub_distrib, ite_mul]
  have hf : f ∈ stageForms S h H ε j := by
    refine Or.inr ⟨i,hi,?_,?_⟩
    · intro t
      unfold f
      split_ifs <;> norm_num <;> omega
    · rw [ev,he,sub_self,norm_zero]
      exact hp
  exact sub_eq_zero.mp ((ev K x).symm.trans ((equationSpace_iff K _ x).mp hx f hf))

theorem singleStageDiagonal24 {I J : Type} [Fintype (Col I J)] {k : ℕ}
    {S : Set ((Fin k → Col I J) → ℤ)} {h : (Fin k → SingleCol I J) → ℂ}
    {H : ℕ → ℤ} {ε : ℕ → ℝ} {j i : ℕ}
    (hi : i < j) (hc : 1 ≤ H i) (hp : 0 < ε i)
    {K : Type} [Field K] {x : (Fin k → Col I J) → K}
    (hx : x ∈ equationSpace K (stageForms S (diagonalTensor ℂ k h) H ε j)) :
    diagonalTensor K k (selectTensor K k x) = x := by
  funext v
  exact stage_equal_coordinates24 hi hc hp hx (selectCol ∘ (collapseCol ∘ v)) v
    (congrArg h (funext fun t => collapse_select (collapseCol (v t))))

#print axioms singleStageDiagonal24
end Q484.Height
