import Mathlib

namespace Q484.Crystal
open Finset
variable {R V β γ : Type} [CommRing R] {t j h : ℕ}

/-- The chosen endpoint of each edge receives v. Free slots receive u. -/
def fourEdgeEntry (u v : V) (δ : Fin h → Fin 2) :
    (Fin h × Fin 2) ⊕ γ → V :=
  Sum.elim (fun a => if a.2 = δ a.1 then v else u) (fun _ => u)

def fourEdgeOwner {n : ℕ} : (Fin n × Fin 4) ⊕ β → Option (Fin n) :=
  Sum.elim (fun a => some a.1) (fun _ => none)

theorem fourEdgeDamage {n : ℕ}
    (p : ((Fin h × Fin 2) ⊕ γ) ≃ ((Fin n × Fin 4) ⊕ β))
    (δ : Fin h → Fin 2) (u v : V) :
    ∃ bad : Finset (Fin n), bad.card ≤ h ∧
      ∀ i ∉ bad, (fun r : Fin 4 => fourEdgeEntry u v δ (p.symm (.inl (i,r)))) =
        fun _ => u := by
  classical
  let owners := univ.image (fun e => fourEdgeOwner (p (.inl (e,δ e))))
  let bad := univ.filter (fun i : Fin n => some i ∈ owners)
  refine ⟨bad, ?_, ?_⟩
  · have hsub : bad.card ≤ owners.card :=
      card_le_card_of_injOn some (fun _ hi => (mem_filter.mp hi).2)
        (fun _ _ _ _ he => Option.some.inj he)
    exact hsub.trans (card_image_le.trans (by simp))
  · intro i hi
    funext r
    cases he : p.symm (.inl (i,r)) with
    | inr a => rfl
    | inl a =>
      change (if a.2 = δ a.1 then v else u) = u
      apply if_neg
      intro eq
      apply hi
      refine mem_filter.mpr ⟨mem_univ _, mem_image.mpr ⟨a.1,mem_univ _,?_⟩⟩
      rw [← eq, Prod.mk.eta, ← he, p.apply_symm_apply]
      rfl

theorem fourEdgePower
    (p : ((Fin h × Fin 2) ⊕ γ) ≃ ((Fin (t-j) × Fin 4) ⊕ β))
    (δ : Fin h → Fin 2) (u v : V)
    (L : R) (F : Fin (t-j) → (Fin 4 → V) → R)
    (diag : ∀ i, L ∣ F i (fun _ => u)) :
    L ^ (t - min t (j+h)) ∣
      ∏ i : Fin (t-j), F i (fun r => fourEdgeEntry u v δ (p.symm (.inl (i,r)))) := by
  classical
  obtain ⟨bad,hb,rest⟩ := fourEdgeDamage p δ u v
  let f := fun i : Fin (t-j) => F i (fun r => fourEdgeEntry u v δ (p.symm (.inl (i,r))))
  have hg : t - min t (j+h) ≤ (univ \ bad).card := by
    rw [card_sdiff_of_subset (subset_univ bad), card_univ, Fintype.card_fin]
    omega
  have hd : ∀ s : Finset (Fin (t-j)), s ⊆ univ \ bad → L ^ s.card ∣ ∏ i ∈ s, f i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      intro hs
      rw [card_insert_of_notMem hi, pow_succ', prod_insert hi]
      apply mul_dvd_mul
      · have hx := (mem_sdiff.mp (hs (mem_insert_self i s))).2
        unfold f
        rw [rest i hx]
        exact diag i
      · exact ih (fun _ hx => hs (mem_insert_of_mem hx))
  change _ ∣ ∏ i, f i
  rw [← prod_sdiff (subset_univ bad) (f := f)]
  exact dvd_mul_of_dvd_left ((pow_dvd_pow L hg).trans (hd _ (le_refl _))) _

#print axioms fourEdgeDamage
#print axioms fourEdgePower
end Q484.Crystal
