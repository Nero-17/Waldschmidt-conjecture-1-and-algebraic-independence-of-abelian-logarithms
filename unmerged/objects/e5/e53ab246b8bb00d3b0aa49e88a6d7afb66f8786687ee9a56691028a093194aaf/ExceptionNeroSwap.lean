import Mathlib

namespace Q484.Crystal

/-- Equal binary weights suffice for transporting a predicate along coordinate swaps. -/
theorem exceptionNeroSwap {I : Type} [Fintype I] [DecidableEq I]
    (P : (I → Fin 2) → Prop)
    (hs : ∀ z : I → Fin 2, P z → ∀ i j : I, P (z ∘ Equiv.swap i j))
    (x y : I → Fin 2)
    (hw : (Finset.univ.filter fun i => x i = 1).card =
      (Finset.univ.filter fun i => y i = 1).card) (hx : P x) : P y := by
  classical
  let ones (z : I → Fin 2) := Finset.univ.filter fun i => z i = 1
  let s := Finset.univ.filter fun z => P z ∧ (ones z).card = (ones y).card
  have hne : s.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hw⟩⟩
  obtain ⟨z, hz, hmin⟩ := s.exists_min_image (fun z => (ones z \ ones y).card) hne
  obtain ⟨hp, he⟩ := (Finset.mem_filter.mp hz).2
  by_cases h : ones z = ones y
  · have eq : z = y := by
      funext i
      have e : z i = 1 ↔ y i = 1 := by
        simpa only [ones, Finset.mem_filter, Finset.mem_univ, true_and] using
          (show i ∈ ones z ↔ i ∈ ones y by rw [h])
      omega
    exact eq ▸ hp
  have mismatch (u v : Finset I) (hne : u ≠ v) (hc : u.card = v.card) :
      ∃ i, i ∈ u ∧ i ∉ v := by
    by_contra! hn
    exact hne (Finset.eq_of_subset_of_card_le (fun i hi => hn i hi) hc.ge)
  obtain ⟨i, hi, hiy⟩ := mismatch _ _ h he
  obtain ⟨j, hj, hjz⟩ := mismatch _ _ (Ne.symm h) he.symm
  let w := z ∘ Equiv.swap i j
  have hwc : (ones w).card = (ones z).card := by
    simpa only [ones, w, Function.comp_apply, Finset.sum_boole, Nat.cast_id] using
      (Equiv.sum_comp (Equiv.swap i j) (fun k => if z k = 1 then (1 : ℕ) else 0))
  have hwmem : w ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hs z hp i j, hwc.trans he⟩
  have hiw : i ∉ ones w := by
    simpa [ones, w] using hjz
  have hlt : ones w \ ones y ⊂ ones z \ ones y := by
    constructor
    · intro k hk
      obtain ⟨hkw, hky⟩ := Finset.mem_sdiff.mp hk
      have hki : k ≠ i := fun e => hiw (e ▸ hkw)
      have hkj : k ≠ j := fun e => hky (e.symm ▸ hj)
      refine Finset.mem_sdiff.mpr ⟨?_, hky⟩
      simpa [ones, w, Equiv.swap_apply_of_ne_of_ne hki hkj] using hkw
    · intro sub
      exact hiw (Finset.mem_sdiff.mp (sub (Finset.mem_sdiff.mpr ⟨hi, hiy⟩))).1
  exact False.elim ((Nat.not_lt_of_ge (hmin w hwmem)) (Finset.card_lt_card hlt))

#print axioms exceptionNeroSwap
end Q484.Crystal
