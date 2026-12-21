import JActualSevenNextBounds
namespace Q484

theorem actual_seven_tail_rank {J n T : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin J) (Fin n) K)
    (h : ∀ i j, i.val + T < J → M i j = 0) :
    M.rank ≤ T := by
  classical
  let A : Matrix (Fin J) (Fin T) K :=
    Matrix.of fun i k => if i.val + T = J + k.val then 1 else 0
  let B : Matrix (Fin T) (Fin n) K :=
    Matrix.of fun k j =>
      if hk : J + k.val ≥ T then M ⟨J + k.val - T, by omega⟩ j else 0
  have he : M = A * B := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i.val + T < J
    · rw [h i j hi]
      symm
      apply Finset.sum_eq_zero
      intro k _
      have hn : i.val + T ≠ J + k.val := by omega
      simp [A, hn]
    · let k : Fin T := ⟨i.val + T - J, by omega⟩
      have hk : i.val + T = J + k.val := by dsimp [k]; omega
      rw [Finset.sum_eq_single k]
      · have ht : J + k.val ≥ T := by omega
        have heq : (⟨J + k.val - T, by omega⟩ : Fin J) = i := by
          apply Fin.ext
          dsimp
          omega
        simp [A, B, hk, ht, heq]
      · intro l _ hl
        have hn : i.val + T ≠ J + l.val := by
          intro he'
          apply hl
          apply Fin.ext
          omega
        simp [A, hn]
      · simp
  rw [he]
  exact (Matrix.rank_mul_le_left A B).trans
    (by simpa using Matrix.rank_le_card_width A)

theorem actual_seven_jet_rank {J n T : ℕ} {K : Type*} [Field K]
    (f : Fin J → Fin n → ℕ → K) :
    (Matrix.of fun (i : Fin J) (j : Fin n) =>
      (∑ t ∈ Finset.range (T + 1), f i j (i.val + t)) -
      (∑ t ∈ (Finset.range (T + 1)).filter (fun t => i.val + t < J),
        f i j (i.val + t))).rank ≤ T := by
  apply actual_seven_tail_rank
  intro i j hi
  by_contra h
  have hs := jet_derivative_error_support (T := T) (f i j) i.isLt h
  omega
end Q484
