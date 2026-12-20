import Q484.Crystal.ExceptionNeroWordSplit
import Q484.Crystal.ExceptionNeroGridWords

namespace Q484.Crystal
open Finset

theorem exceptionNeroOrderedGrid {K I R B : Type} [Field K] [Fintype I] [Nonempty I]
    (d : ℕ) (hd : 8 ≤ d)
    (T : R → B → (I × Fin 5 → Fin (4*d+1)) → K)
    (w : R → I → Fin (4*d) → Fin 4) (π : R → I → Fin 4 → Bool)
    (hw : ∀ r i, (univ.filter (fun j => π r i (w r i j) = true)).card = 2*d) :
    ∃ (n : ℕ) (row : Fin n → R) (σ : Fin 2 × Fin n → I → Equiv.Perm (Fin (4*d))),
      Function.Injective (fun t i => w (row t.2) i ∘ σ t i) ∧
      Submodule.span K (Set.range fun p : Fin n × B => T (row p.1) p.2) =
      Submodule.span K (Set.range fun p : R × B => T p.1 p.2) := by
  classical
  let A (r : R) := Fintype.piFinset (fun i : I =>
    univ.image (fun s : Equiv.Perm (Fin (4*d)) => w r i ∘ s))
  have hA (r : R) : ((4*d).choose (2*d)) ^ Fintype.card I ≤ (A r).card := by
    unfold A
    rw [Fintype.card_piFinset]
    simpa only [prod_const,card_univ] using
      (Finset.prod_le_prod' (s := (univ : Finset I))
        (fun i _ => exceptionNeroWordSplit d (w r i) (π r i) (hw r i)))
  obtain ⟨n,row,word,inj,mem,span⟩ := exceptionNeroGridWords d hd T A hA
  have lift (t : Fin 2 × Fin n) (i : I) :
      ∃ s : Equiv.Perm (Fin (4*d)), w (row t.2) i ∘ s = word t i := by
    obtain ⟨s,_,eq⟩ := mem_image.mp (Fintype.mem_piFinset.mp (mem t) i)
    exact ⟨s,eq⟩
  choose σ hσ using lift
  refine ⟨n,row,σ,?_,span⟩
  have eq : (fun t i => w (row t.2) i ∘ σ t i) = word := funext fun t => funext (hσ t)
  rw [eq]
  exact inj

#print axioms exceptionNeroOrderedGrid
end Q484.Crystal
