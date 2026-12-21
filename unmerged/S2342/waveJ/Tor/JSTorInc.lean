import JPTorCount
import Mathlib
namespace Q484.Local
open scoped Classical
abbrev fwIndex (n g L : ℕ) := Fin (n+1) × {S : Finset (Fin L) // S.card = g+1}
theorem fw_incidence_subset_card (n g L : ℕ) :
    Fintype.card (fwIndex n g L) = (n+1) * L.choose (g+1) := by
  classical
  let e : {S : Finset (Fin L) // S.card = g + 1} ≃
      ↥((Finset.univ : Finset (Fin L)).powersetCard (g + 1)) :=
    { toFun := fun S => ⟨S.val, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, S.property⟩⟩
      invFun := fun S => ⟨S.val, (Finset.mem_powersetCard.mp S.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold fwIndex
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_congr e,
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
noncomputable def fw_incidence_subset_embedding {g L : ℕ}
    (S : {S : Finset (Fin L) // S.card = g + 1}) : Fin (g + 1) ↪ Fin L :=
  ((Fintype.equivFinOfCardEq
    (show Fintype.card ↥S.val = g + 1 from
      (Fintype.card_coe S.val).trans S.property)).symm.toEmbedding).trans
      (Function.Embedding.subtype fun i => i ∈ S.val)
variable {Row Grid : Type} [Fintype Row] [Fintype Grid] {n g L : ℕ}
    (v : Row ≃ (Fin (n+1) → Grid)) (P : (Fin (g+1) → Grid) → Prop)
noncomputable def fwIncEvent (t : fwIndex n g L) : Finset (Fin L → Row) :=
  Finset.univ.filter (fun x : Fin L → Row =>
    P (fun a => v (x (fw_incidence_subset_embedding t.2 a)) t.1))
theorem fwMarkedSample_sum_ratio {N C : ℕ}
    (hc : (Finset.univ.filter P).card * N^2 ≤ C * Fintype.card Grid ^ (g+1)) :
    (∑ t : fwIndex n g L, (fwIncEvent v P t).card) * N^2 ≤
        (n+1) * L.choose (g+1) * C * Fintype.card (Fin L → Row) := by
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _t : fwIndex n g L, C * Fintype.card (Fin L → Row) :=
      Finset.sum_le_sum (fun t _ => fwMarkedSample_ratio v
        (fw_incidence_subset_embedding t.2) t.1 P hc)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, fw_incidence_subset_card,
        mul_assoc ((n+1) * L.choose (g+1))]
end Q484.Local
