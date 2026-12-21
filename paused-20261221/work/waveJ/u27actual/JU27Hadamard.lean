import Q484.Unnumbered.SubIndexMargin
import JU27Margin

namespace Q484.Tensor

open Module Q484.Stopping

theorem u27_index_ne_one {E G κ : Type*} [AddCommGroup E] [AddCommGroup G]
    [Fintype κ] (hκ : Fintype.card κ = 9) {n : ℕ}
    (b : Basis (Fin n) ℤ E) (T : AddSubgroup E) (t : Basis (Fin n) ℤ T)
    (x : E →ₗ[ℤ] (κ → ℤ))
    (hi : LinearIndependent ℂ (fun i => integralForm ℂ (x (t i))))
    (f : E →+ G) (S : AddSubgroup G)
    (B : ℝ) (hB : 0 < B) (h : ∀ i j, |(x (t i) j : ℝ)| ≤ B)
    (hlarge : (3 : ℝ)^9 < ((S ⊔ T.map f).index : ℝ) / B^n) :
    (S ⊔ f.range).index ≠ 1 := by
  intro hs
  obtain ⟨hl, hu, _⟩ := subIndexMargin hκ b T t x hi f S hs B hB h
  obtain ⟨e, _⟩ := integralForm_column_basis (fun i => x (t i)) hi
  have hn := Fintype.card_le_of_embedding e
  rw [Fintype.card_fin, hκ] at hn
  rw [show Real.sqrt 9 = 3 by norm_num] at hu
  exact hlarge.not_ge (Q484.JU27Margin.margin_bound hn hB
    (by exact_mod_cast hl : ((S ⊔ T.map f).index : ℝ) ≤ (T.index : ℝ)) hu)

end Q484.Tensor
