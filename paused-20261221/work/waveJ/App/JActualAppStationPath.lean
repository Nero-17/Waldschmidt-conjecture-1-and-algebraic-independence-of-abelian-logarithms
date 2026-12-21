import JActualAppUniform
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Q484.OneEquation

theorem actualStationPath29 {T : Type} (y : T → ℝ × ℝ) (v : ℕ → T) (n : ℕ)
    (simple : ∀ i j, i < j → j ≤ n → v i ≠ v j)
    (covers : ∀ t, ∃ i ≤ n, v i = t) :
    TreeSpan y Set.univ (∑ i ∈ Finset.range n, cartesianLength (y (v i)) (y (v (i+1)))) := by
  have path (k : ℕ) (hk : k ≤ n) :
      TreeSpan y {t | ∃ i ≤ k, v i = t}
        (∑ i ∈ Finset.range k, cartesianLength (y (v i)) (y (v (i+1)))) := by
    induction k with
    | zero =>
      have he : {t | ∃ i ≤ 0, v i = t} = {v 0} := by ext t; simp [eq_comm]
      rw [he, Finset.sum_range_zero]
      exact TreeSpan.root _
    | succ k ih =>
      have he : {t | ∃ i ≤ k+1, v i = t} = insert (v (k+1)) {t | ∃ i ≤ k, v i = t} := by
        ext t
        constructor
        · rintro ⟨i,hi,rfl⟩
          rcases Nat.eq_or_lt_of_le hi with rfl | h
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ ⟨i, by omega, rfl⟩
        · rintro (h | ⟨i,hi,rfl⟩)
          · exact ⟨k+1,le_rfl,h.symm⟩
          · exact ⟨i,by omega,rfl⟩
      have old : v k ∈ {t | ∃ i ≤ k, v i = t} := ⟨k,le_rfl,rfl⟩
      have fresh : v (k+1) ∉ {t | ∃ i ≤ k, v i = t} := by
        rintro ⟨i,hi,h⟩
        exact simple i (k+1) (by omega) hk h
      rw [he, Finset.sum_range_succ]
      exact TreeSpan.step (ih (by omega)) old fresh
  have all : {t | ∃ i ≤ n, v i = t} = Set.univ := Set.eq_univ_of_forall covers
  rw [← all]
  exact path n le_rfl

#print axioms actualStationPath29
end Q484.Spectral
