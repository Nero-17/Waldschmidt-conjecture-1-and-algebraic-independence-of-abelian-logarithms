import JTNRankRank
namespace Q484.JUNRankSum
theorem sigma_common_relation {F ι κ : Type} [Field F]
    [Fintype ι] [Fintype κ]
    (J : ι → Type) [∀ i, Fintype (J i)]
    (K : ∀ i, J i → Type) [∀ i j, Fintype (K i j)]
    (m n : ℕ)
    (hJ : ∀ i, Fintype.card (J i) ≤ m)
    (hK : ∀ i j, Fintype.card (K i j) ≤ n)
    (h : Fintype.card ι * m * n < Fintype.card κ)
    (A : Matrix (Σ i, Σ j, K i j) κ F) :
    ∃ x : κ → F, x ≠ 0 ∧ ∀ i, ∀ j : J i, ∀ k : K i j,
        ∑ c, A ⟨i, j, k⟩ c * x c = 0 := by
  classical
  have hl : Fintype.card (Σ i, Σ j, K i j) < Fintype.card κ := by
    simp only [Fintype.card_sigma]
    calc
      _ ≤ ∑ _i : ι, m * n := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ ≤ ∑ _j : J i, n := Finset.sum_le_sum fun j _ => hK i j
          _ = Fintype.card (J i) * n := by simp
          _ ≤ m * n := Nat.mul_le_mul_right n (hJ i)
      _ = Fintype.card ι * m * n := by simp [Nat.mul_assoc]
      _ < Fintype.card κ := h
  obtain ⟨x, hx, hz⟩ := Q484.JTNRank.common_relation A hl
  exact ⟨x, hx, fun i j k => hz ⟨i, j, k⟩⟩
end Q484.JUNRankSum
