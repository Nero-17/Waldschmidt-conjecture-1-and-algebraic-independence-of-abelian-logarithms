import JPTorCount
namespace Q484.Local
open scoped Classical
theorem fwSimultaneousBadCard {Grid : Type} [Fintype Grid]
    (P : Grid → Prop) (k : ℕ) :
    (Finset.univ.filter (fun x : Fin k → Grid => ∀ i, P (x i))).card =
      (Finset.univ.filter P).card ^ k := by
  classical
  let e : {x : Fin k → Grid // ∀ i, P (x i)} ≃ (Fin k → {g // P g}) :=
    { toFun := fun x i => ⟨x.val i, x.property i⟩
      invFun := fun x => ⟨fun i => (x i).val, fun i => (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype] using Fintype.card_congr e
theorem fwMarkedSample_tail {Row Grid : Type} [Fintype Row] [Fintype Grid]
    {n k draws a b : ℕ} (v : Row ≃ (Fin (n+1) → Grid))
    (e : Fin k ↪ Fin draws) (i : Fin (n+1)) (P : Grid → Prop)
    (h : b * (Finset.univ.filter P).card ≤ a * Fintype.card Grid) :
    b ^ k * (Finset.univ.filter (fun x : Fin draws → Row =>
      ∀ j, P (v (x (e j)) i))).card ≤ a ^ k * Fintype.card (Fin draws → Row) := by
  classical
  have hc := fwMarkedSample_count v e i (fun z => ∀ j, P (z j))
  have he : (Finset.univ.filter (fun x : Fin draws → Row =>
      ∀ j, P (v (x (e j)) i))).card = (Finset.univ.filter P).card ^ k *
        Fintype.card ((Fin k → Fin n → Grid) × (Fin (draws-k) → Row)) := by
    rw [← fwSimultaneousBadCard P k]
    refine Eq.trans ?_ (Eq.trans hc ?_)
    · apply congrArg Finset.card
      ext x
      simp
    · apply congrArg (fun m : ℕ => m *
        Fintype.card ((Fin k → Fin n → Grid) × (Fin (draws-k) → Row)))
      apply congrArg Finset.card
      ext z
      simp
  have ht : Fintype.card (Fin draws → Row) = Fintype.card Grid ^ k *
      Fintype.card ((Fin k → Fin n → Grid) × (Fin (draws-k) → Row)) := by
    rw [Fintype.card_congr (fwMarkedSample v e i), Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin]
  rw [he, ht, ← mul_assoc (b ^ k), ← mul_assoc (a ^ k), ← mul_pow, ← mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h k)
end Q484.Local
