import Q484.Readout.WordDegree

namespace Q484.HeightGrid
open Q484.Readout
open scoped Classical

def rank61Push {D d : ℕ} (π : Fin D → Fin d) (l : Fin D → ℕ) (i : Fin d) : ℕ :=
  ∑ j, if π j = i then l j else 0

def rank61Labels (D n : ℕ) : Finset (Fin D → ℕ) :=
  Finset.univ.image (fun w : Fin n → Fin D => wordIndex ⟨n,w⟩)

theorem rank61SingleWords {D d n : ℕ} {R : Type*} [AddCommMonoid R]
    (π : Fin D → Fin d) (a : (Fin n → Fin D) → R) (k : Fin d → ℕ) :
    wordCoefficient (fun u : Fin n → Fin d =>
      ∑ w : Fin n → Fin D with π ∘ w = u, a w) k =
      ∑ l ∈ rank61Labels D n with rank61Push π l = k, wordCoefficient a l := by
  have hp (w : Fin n → Fin D) :
      rank61Push π (wordIndex ⟨n,w⟩) = wordIndex ⟨n,π ∘ w⟩ := by
    funext i
    unfold rank61Push wordIndex
    rw [← Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    simp [Function.comp_apply, eq_comm]
  have distribute (p : Prop) [Decidable p] (g : (Fin n → Fin D) → R) :
      (if p then ∑ w, g w else 0) = ∑ w, if p then g w else 0 := by
    by_cases h : p <;> simp [h]
  unfold wordCoefficient
  simp only [Finset.sum_filter, distribute]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  have hw : wordIndex ⟨n,w⟩ ∈ rank61Labels D n :=
    Finset.mem_image_of_mem _ (Finset.mem_univ w)
  rw [Finset.sum_eq_single_of_mem (π ∘ w) (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem (wordIndex ⟨n,w⟩) hw]
  · simp [hp]
  · intro l _ hl
    simp [Ne.symm hl]
  · intro u _ hu
    simp [Ne.symm hu]

#print axioms rank61SingleWords
end Q484.HeightGrid
