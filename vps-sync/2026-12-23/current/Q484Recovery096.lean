import JV10Project1720
import JV10Translate1720
open Finset Q484.Division Q484.Readout Q484.Criterion
open scoped Classical Fin.CommRing
namespace Q484.Main
noncomputable section

private def split096 {n : ℕ} {T : Type} [AddCommGroup T]
    (j : Option (Fin n)) (v : T) :
    (Option (Fin n) → T) ≃ T × (Fin n → T) where
  toFun a := (v + a j, fun i => a (Equiv.swap j none (some i)))
  invFun z k := (Equiv.swap j none k).elim (z.1 - v) z.2
  left_inv a := by
    funext k
    change (Equiv.swap j none k).elim (v + a j - v)
      (fun i => a (Equiv.swap j none (some i))) = a k
    rw [add_sub_cancel_left]
    have h : ∀ l : Option (Fin n), l.elim (a j)
        (fun i => a (Equiv.swap j none (some i))) = a (Equiv.swap j none l) := by
      intro l
      cases l <;> simp
    rw [h, Equiv.swap_apply_self]
  right_inv z := by
    apply Prod.ext
    · change v + (Equiv.swap j none j).elim (z.1 - v) z.2 = z.1
      simp [add_comm]
    · funext i
      change (Equiv.swap j none (Equiv.swap j none (some i))).elim (z.1 - v) z.2 = z.2 i
      rw [Equiv.swap_apply_self]
      rfl

variable {n N : ℕ} [NeZero N]
def labels096 (b : Fin n → ZMod N) (x : FullGrid (Fin n) N) (j : Option (Fin n)) :=
  j.elim (x.2.1 + x.1.val • b) x.2.2

theorem translated096 (b : Fin n → ZMod N) (x : FullGrid (Fin n) N)
    (a : Option (Fin n) → Fin n → ZMod N) (j : Option (Fin n)) :
    labels096 b (x + gridTorsionEmbed (Fin n) N a) j = labels096 b x j + a j := by
  cases j with
  | none =>
    change x.2.1 + a none + (x.1 + 0).val • b = x.2.1 + x.1.val • b + a none
    rw [add_zero, add_right_comm]
  | some i => rfl

theorem projectedCount096 (b : Fin n → ZMod N) (x : FullGrid (Fin n) N)
    (bad : Finset (Fin n → ZMod N)) :
    let failures := fun j : Option (Fin n) =>
      univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        labels096 b (x + gridTorsionEmbed (Fin n) N a) j ∈ bad
    (∀ j, (failures j).card = bad.card * Fintype.card (Fin n → Fin n → ZMod N)) ∧
    (univ.biUnion failures).card ≤
      Fintype.card (Option (Fin n)) * (bad.card * Fintype.card (Fin n → Fin n → ZMod N)) := by
  intro failures
  have hc (j : Option (Fin n)) :
      (failures j).card = bad.card * Fintype.card (Fin n → Fin n → ZMod N) := by
    let e := split096 j (labels096 b x j)
    have he : (failures j).map e.toEmbedding =
        bad ×ˢ (univ : Finset (Fin n → Fin n → ZMod N)) := by
      ext z
      obtain ⟨a,rfl⟩ := e.surjective z
      change e.toEmbedding a ∈ _ ↔ _
      rw [mem_map', mem_product]
      simp only [failures, mem_filter, mem_univ, true_and, and_true, translated096]
      rfl
    rw [← card_map (f := e.toEmbedding), he, card_product, card_univ]
  refine ⟨hc, (card_biUnion_le).trans ?_⟩
  simp [hc]
end
end Q484.Main
