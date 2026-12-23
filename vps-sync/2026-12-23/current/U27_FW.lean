import Q484.Unnumbered.AppAFWPriceN6

namespace Q484.Tensor
open Q484.Stopping Filter

theorem u27_FW {κ ι : Type} [Fintype κ] [DecidableEq κ]
    {l : Filter ι} {m : ι → ℕ} {z H : ι → ℤ}
    (p : ∀ i, FWSideTest κ (m i) (z i) (H i))
    (growth : (∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, (p i).scale ≤ (m i : ℝ)^δ) ∨
      (∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ((p i).B : ℝ) ≤ (p i).scale ^ δ)) :
    (∀ i, 1 ≤ (p i).n + 1 ∧ (p i).n + 1 ≤ 9 ∧
      ((p i).B : ℝ)^((p i).n+1) ≤
        ((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ((p i).B : ℝ)^((p i).n+1) ≤ (m i : ℝ)^ε := by
  obtain ⟨price, subpower⟩ := appAFWPriceN6 p growth
  refine ⟨fun i => ?_, subpower⟩
  obtain ⟨u,_⟩ := integralForm_column_basis (p i).a (p i).lin
  have hd := Fintype.card_le_of_injective (fun j => (p i).e (u j))
    ((p i).e.injective.comp u.injective)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hd
  exact ⟨Nat.succ_pos _, hd, (price i).trans (p i).index⟩

end Q484.Tensor
