import Q484.Crystal.ExceptionNeroGridCompress
import Q484.Crystal.ExceptionNeroWordCapacity
namespace Q484.Crystal

/-- The joint five-shear grid controls the number of independent readouts.
Two disjoint ordered words are reserved for each retained physical row. -/
theorem exceptionNeroGridWords {K I R B W : Type} [Field K] [Fintype I] [Nonempty I]
    [DecidableEq W] (d : ℕ) (hd : 8 ≤ d)
    (T : R → B → (I × Fin 5 → Fin (4*d+1)) → K)
    (A : R → Finset W)
    (hA : ∀ r, ((4*d).choose (2*d)) ^ Fintype.card I ≤ (A r).card) :
    ∃ (n : ℕ) (row : Fin n → R) (word : Fin 2 × Fin n → W),
      Function.Injective word ∧ (∀ t, word t ∈ A (row t.2)) ∧
      Submodule.span K (Set.range fun p : Fin n × B => T (row p.1) p.2) =
      Submodule.span K (Set.range fun p : R × B => T p.1 p.2) := by
  classical
  obtain ⟨n,row,hn,hs⟩ := exceptionNeroGridCompress T
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Nat.mul_comm (Fintype.card I) 5, pow_mul] at hn
  have cap := exceptionNeroWordCapacity (fun _ : I => d) (fun _ => hd)
  simp only [Finset.prod_const,Finset.card_univ] at cap
  have bound (i : Fin n) : 2 * Fintype.card (Fin n) ≤ (A (row i)).card := by
    rw [Fintype.card_fin]
    exact (Nat.mul_le_mul_left 2 hn).trans (cap.trans (hA _))
  obtain ⟨w,hw,mem⟩ := exceptionNeroWordSelect (fun i => A (row i)) bound
  exact ⟨n,row,w,hw,mem,hs⟩

#print axioms exceptionNeroGridWords
end Q484.Crystal
