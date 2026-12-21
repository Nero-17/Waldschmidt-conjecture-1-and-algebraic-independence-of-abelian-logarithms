import Q484.SignedFull.SinglePullForms28

namespace Q484.Height
open Q484.Main Q484.Stopping Q484.Readout Q484.Crystal
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem singlePullStop28 (k : ℕ) (S : Set ((Fin k → Col I J) → ℤ))
    (x : (Fin k → SingleCol I J) → ℂ) (H : ℕ → ℤ) (ε : ℕ → ℝ) (j : ℕ)
    (hH : 1 ≤ H j) (hε : 0 < ε j)
    (stop : equationSpace ℂ (stageForms S (diagonalTensor ℂ k x) H ε (j+1)) =
      equationSpace ℂ (stageForms S (diagonalTensor ℂ k x) H ε j)) :
    ∀ y ∈ integralSolutions (stageForms S (diagonalTensor ℂ k x) H ε j),
      diagonalTensor ℤ k (selectTensor ℤ k y) = y := by
  intro y hy
  have h := (integralSolutions_complex _ y).mp hy
  rw [← stop] at h
  have next := (integralSolutions_complex _ y).mpr h
  funext v
  let u := selectCol ∘ (collapseCol ∘ v)
  let f : (Fin k → Col I J) → ℤ := fun w =>
    (if u = w then 1 else 0) - (if v = w then 1 else 0)
  have same : collapseCol ∘ u = collapseCol ∘ v :=
    funext fun i => collapse_select (collapseCol (v i))
  have hf : f ∈ stageForms S (diagonalTensor ℂ k x) H ε (j+1) := by
    refine Or.inr ⟨j, Nat.lt_succ_self _, ?_, ?_⟩
    · intro w
      unfold f
      rw [abs_le]
      split_ifs <;> constructor <;> omega
    · change ‖∑ w, (f w : ℂ) * x (collapseCol ∘ w)‖ < ε j
      simpa [f, sub_mul, Finset.sum_sub_distrib, ite_mul, same] using hε
  have eq := (integralSolutions_iff _ y).mp next f hf
  change y u = y v
  simpa [f, sub_mul, Finset.sum_sub_distrib, ite_mul, sub_eq_zero] using eq

#print axioms singlePullStop28
end Q484.Height
