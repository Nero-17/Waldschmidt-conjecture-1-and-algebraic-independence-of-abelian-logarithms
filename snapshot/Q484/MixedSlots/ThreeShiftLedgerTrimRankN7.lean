import Q484.MixedFull.ProductJet
import Q484.Readout.StationShift

namespace Q484.MixedSlots
open Q484.Mixed Q484.Local Q484.Smooth Q484.Arch
open scoped Classical

theorem threeShiftLedgerTrimRankN7 {G F : Type} [Fintype G] [DecidableEq G] [Field F]
    {d : ℕ} (J : ℕ) (σ : F →+* ℂ) (a b : G → (Fin d → ℕ) → F) (bad : Finset G)
    (agree : ∀ y ∉ bad, ∀ j, a y j = b y j) :
    ((productJet J a).map σ - (productJet J b).map σ).rank ≤
      bad.card * Fintype.card (JetIndex d J) := by
  let s := (Finset.univ : Finset (JetIndex d J)) ×ˢ bad
  let A := (productJet J a).map σ - (productJet J b).map σ
  have hz : ∀ i j, j ∉ s → A i j = 0 := by
    intro i j hj
    have hb : j.2 ∉ bad := fun h => hj (Finset.mem_product.mpr ⟨Finset.mem_univ _,h⟩)
    simp only [A, Matrix.sub_apply, Matrix.map_apply, productJet, shiftedJet,
      Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk, Equiv.Perm.one_apply]
    rw [agree j.2 hb, sub_self]
  let B : Matrix (JetIndex d J × G) ↥s ℂ := Matrix.of fun i j => A i j.val
  let C : Matrix ↥s (JetIndex d J × G) ℂ := Matrix.of fun j x => if x = j.val then 1 else 0
  have hf : A = B * C := by
    ext i x
    rw [Matrix.mul_apply]
    by_cases hx : x ∈ s
    · rw [Finset.sum_eq_single (⟨x,hx⟩ : ↥s)]
      · simp [B,C]
      · intro j _ hj
        have hn : x ≠ j.val := fun he => hj (Subtype.ext he.symm)
        simp [C,hn]
      · simp
    · rw [hz i x hx]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have hn : x ≠ j.val := fun he => hx (he.symm ▸ j.property)
      simp [C,hn]
  change A.rank ≤ _
  rw [hf]
  refine (Matrix.rank_mul_le_left B C).trans (B.rank_le_card_width.trans ?_)
  rw [Fintype.card_coe]
  simp only [s, Finset.card_product, Finset.card_univ, Nat.mul_comm, le_refl]

#print axioms threeShiftLedgerTrimRankN7
end Q484.MixedSlots
