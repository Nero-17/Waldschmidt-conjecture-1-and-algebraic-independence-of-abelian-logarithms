import JTNRankRank
namespace Q484.JTNRank
theorem sample_kernel_deficit {F I L : Type} [Field F] [Fintype I] [Fintype L] [DecidableEq L]
    (J : I → Type) [∀ i, Fintype (J i)] (n : ∀ i, J i → ℕ)
    (A : Matrix (Σ i, Σ j, Fin (n i j)) L F)
    (d : ℕ) (hd : 0 < d)
    (h : (∑ i, ∑ j, n i j) + d ≤ Fintype.card L) :
    d ≤ Module.finrank F (LinearMap.ker A.toLin') ∧
    ∃ x : L → F, x ≠ 0 ∧ ∀ i, ∀ j : J i, ∀ k : Fin (n i j),
        ∑ l, A ⟨i, ⟨j, k⟩⟩ l * x l = 0 := by
  classical
  have hdim := kernel_lower A
  simp only [Fintype.card_sigma, Fintype.card_fin] at hdim
  have hrows : Fintype.card (Σ i, Σ j, Fin (n i j)) < Fintype.card L := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    omega
  obtain ⟨x, hx, hA⟩ := common_relation A hrows
  exact ⟨by omega, x, hx, fun i j k => hA ⟨i, ⟨j, k⟩⟩⟩
end Q484.JTNRank
