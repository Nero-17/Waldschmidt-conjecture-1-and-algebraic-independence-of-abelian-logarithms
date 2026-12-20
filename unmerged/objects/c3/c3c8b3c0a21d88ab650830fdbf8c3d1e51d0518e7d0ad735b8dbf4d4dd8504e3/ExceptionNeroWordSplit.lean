import Mathlib

namespace Q484.Crystal
open Finset

private theorem neroSplitPerm {n : ℕ} (S T : Finset (Fin n)) (h : S.card = T.card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j, σ j ∈ T ↔ j ∈ S := by
  classical
  let e : S ≃ T := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using h)
  let f : ↥(Sᶜ) ≃ ↥(Tᶜ) := Fintype.equivOfCardEq
    (by simp only [Fintype.card_coe,card_compl,h])
  let g (i : Fin n) := if hi : i ∈ S then (e ⟨i,hi⟩).val else
    (f ⟨i,mem_compl.mpr hi⟩).val
  have mem (j : Fin n) : g j ∈ T ↔ j ∈ S := by
    by_cases hj : j ∈ S
    · rw [iff_true_intro hj,iff_true]
      exact (show g j ∈ T by simpa only [g,dite_eq_left hj] using (e ⟨j,hj⟩).property)
    · simp only [g,dite_eq_right hj,iff_false_intro hj,iff_false]
      exact mem_compl.mp (f ⟨j,mem_compl.mpr hj⟩).property
  have inj : Function.Injective g := by
    intro i j hij
    have hs : i ∈ S ↔ j ∈ S := by rw [← mem i,← mem j,hij]
    by_cases hi : i ∈ S
    · have hj := hs.mp hi
      simp only [g,dite_eq_left hi,dite_eq_left hj] at hij
      exact congrArg Subtype.val (e.injective (Subtype.ext hij))
    · have hj := mt hs.mpr hi
      simp only [g,dite_eq_right hi,dite_eq_right hj] at hij
      exact congrArg Subtype.val (f.injective (Subtype.ext hij))
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj),mem⟩

theorem exceptionNeroWordSplit (d : ℕ) (w : Fin (4*d) → Fin 4) (π : Fin 4 → Bool)
    (hw : (univ.filter (fun j => π (w j) = true)).card = 2*d) :
    (4*d).choose (2*d) ≤
      (univ.image (fun σ : Equiv.Perm (Fin (4*d)) => w ∘ σ)).card := by
  classical
  let A := univ.image (fun σ : Equiv.Perm (Fin (4*d)) => w ∘ σ)
  let pick (x : Fin (4*d) → Fin 4) := univ.filter (fun j => π (x j) = true)
  have hs : powersetCard (2*d) (univ : Finset (Fin (4*d))) ⊆ A.image pick := by
    intro S hS
    obtain ⟨σ,hσ⟩ := neroSplitPerm S (pick w) ((mem_powersetCard.mp hS).2.trans hw.symm)
    refine mem_image.mpr ⟨w ∘ σ,mem_image.mpr ⟨σ,mem_univ _,rfl⟩,?_⟩
    ext j
    simpa only [pick,mem_filter,mem_univ,true_and,Function.comp_apply] using hσ j
  simpa only [card_powersetCard,card_univ,Fintype.card_fin] using
    (card_le_card hs).trans (card_image_le (f := pick) (s := A))

#print axioms exceptionNeroWordSplit
end Q484.Crystal

