import JPTorSample
namespace Q484.Local
variable {Row Grid : Type} [Fintype Row] [Fintype Grid] {n : ℕ}
    (v : Row ≃ (Fin (n+1) → Grid)) (i : Fin (n+1)) (P : Grid → Prop) [DecidablePred P]
theorem fw_row_filter_card :
    (Finset.univ.filter (fun r : Row => P (v r i))).card =
      (Finset.univ.filter P).card * Fintype.card Grid ^ n := by
  classical
  let e := v.trans (fwSingleFactor i Grid)
  let f : {r : Row // P (v r i)} ≃ {x : Grid // P x} × (Fin n → Grid) := {
    toFun := fun r => (⟨(e r.val).1, r.property⟩, (e r.val).2)
    invFun := fun y => ⟨e.symm (y.1.val, y.2), by
      change P (e (e.symm (y.1.val, y.2))).1
      rw [e.apply_symm_apply]
      exact y.1.property⟩
    left_inv := fun r => Subtype.ext (e.symm_apply_apply r.val)
    right_inv := by
      intro y
      apply Prod.ext
      · apply Subtype.ext
        exact congrArg Prod.fst (e.apply_symm_apply (y.1.val, y.2))
      · change (e (e.symm (y.1.val, y.2))).2 = y.2
        rw [e.apply_symm_apply]
  }
  simpa only [Fintype.card_subtype, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin] using Fintype.card_congr f
theorem fw_row_filter_cross :
    (Finset.univ.filter (fun r : Row => P (v r i))).card * Fintype.card Grid =
      (Finset.univ.filter P).card * Fintype.card Row := by
  rw [fw_row_filter_card v i P, Fintype.card_congr v, Fintype.card_fun,
    Fintype.card_fin, pow_succ, mul_assoc]
end Q484.Local
