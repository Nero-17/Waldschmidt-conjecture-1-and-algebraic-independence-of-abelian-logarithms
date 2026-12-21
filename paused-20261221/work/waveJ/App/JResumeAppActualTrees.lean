import JResumeAppTrees
namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical

theorem actualStarSpan {U : Type} [Fintype U] [DecidableEq U]
    (x : U → ℝ × ℝ) (r : U) :
    TreeSpan x Set.univ (∑ b ∈ Finset.univ.erase r, cartesianLength (x r) (x b)) := by
  have star (s : Finset U) (hr : r ∉ s) :
      TreeSpan x (insert r (↑s : Set U))
        (∑ b ∈ s, cartesianLength (x r) (x b)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (TreeSpan.root (p := x) r)
    | @insert b s hb ih =>
      have hbr : b ≠ r := by
        intro h
        subst b
        exact hr (Finset.mem_insert_self _ _)
      have hrs : r ∉ s := fun h => hr (Finset.mem_insert_of_mem h)
      have hnew : b ∉ insert r (↑s : Set U) := by simp [hbr, hb]
      have hold : r ∈ insert r (↑s : Set U) := Set.mem_insert _ _
      rw [Finset.sum_insert hb, add_comm, Finset.coe_insert, Set.insert_comm r b]
      exact TreeSpan.step (ih hrs) hold hnew
  have hall : insert r (↑(Finset.univ.erase r) : Set U) = Set.univ := by
    ext b
    by_cases h : b = r <;> simp [h]
  rw [← hall]
  exact star _ (Finset.notMem_erase _ _)
theorem actualStarSelectors {I U S α : Type} [Fintype I] [Fintype U] [du : DecidableEq U]
    [Fintype S] [Fintype α] (x : I → U → ℝ × ℝ) (r : I → U) (e : I → S → U) (s : I → S) (X : I → S → Type) :
    ∃ edges : I → Finset (U × U),
      (∑ i, ∑ k ∈ edges i, cartesianLength (x i k.1) (x i k.2)) ≤ (∑ i, ∑ b ∈ Finset.univ.erase (r i), cartesianLength (x i (r i)) (x i b)) ∧
      ∀ i (coeff : α → ℂ) (A : ∀ j, α → X i j → ℂ) (z : ∀ j, X i j),
        (∑ f : U → α,
          (∏ k ∈ edges i, if f k.1 = f k.2 then (1 : ℂ) else 0) *
            (coeff (f (e i (s i))) * ∏ j, A j (f (e i j)) (z j))) =
          ∑ a : α, coeff a * ∏ j, A j a (z j) := by
  have hdec : du = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst du
  exact simultaneousTreeSelectors (α := α) x
    (fun i => ∑ b ∈ Finset.univ.erase (r i), cartesianLength (x i (r i)) (x i b))
    _ (fun i => ⟨_, actualStarSpan (x i) (r i), le_rfl⟩) le_rfl e s X

end Q484.Crystal.NeroFirstCopy