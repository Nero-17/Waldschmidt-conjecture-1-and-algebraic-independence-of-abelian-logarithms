import JU27Hadamard
import JU27Margin

namespace Q484.Tensor

open Module Q484.Stopping

theorem fullRankIndexBranches {E G κ : Type*} [AddCommGroup E] [AddCommGroup G] [Finite G]
    [Fintype κ] (hκ : Fintype.card κ = 9) {n : ℕ}
    (b : Basis (Fin n) ℤ E) (T : AddSubgroup E) (t : Basis (Fin n) ℤ T)
    (x : E →ₗ[ℤ] (κ → ℤ))
    (hi : LinearIndependent ℂ (fun i => integralForm ℂ (x (t i))))
    (f : E →+ G) (S : AddSubgroup G)
    (B : ℝ) (hB : 0 < B) (h : ∀ i j, |(x (t i) j : ℝ)| ≤ B)
    (hlarge : (3 : ℝ)^9 < ((S ⊔ T.map f).index : ℝ) / B^n) :
    1 < (S ⊔ f.range).index ∧
      (S ⊔ f.range).index ≤ (S ⊔ T.map f).index ∧ (S ⊔ T.map f).index ≤ S.index := by
  have hne := u27_index_ne_one hκ b T t x hi f S B hB h hlarge
  have hle : T.map f ≤ f.range := by
    rintro _ ⟨y, _, rfl⟩
    exact ⟨y, rfl⟩
  have hpos (H : AddSubgroup G) : 0 < H.index := by
    change 0 < Nat.card (G ⧸ H)
    exact Nat.card_pos
  have hd : (S ⊔ f.range).index ∣ (S ⊔ T.map f).index :=
    AddSubgroup.index_dvd_of_le (sup_le_sup_left hle S)
  have hs : (S ⊔ T.map f).index ∣ S.index :=
    AddSubgroup.index_dvd_of_le le_sup_left
  have hp := hpos (S ⊔ f.range)
  exact ⟨by omega, Nat.le_of_dvd (hpos _) hd, Nat.le_of_dvd (hpos _) hs⟩

end Q484.Tensor