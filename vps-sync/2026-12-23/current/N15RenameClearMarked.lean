import Q484Recovery136Cond

namespace Q484.N15
open MvPolynomial
open scoped Classical

variable {α T : Type*} {g : ℕ} (e : α ↪ (Fin g ⊕ T))

private theorem markedDegreeMap (m : α →₀ ℕ) :
    (m.mapDomain e).sum (fun _ n => n) = m.sum (fun _ n => n) :=
  Finsupp.sum_mapDomain_index_inj e.injective

private theorem markedRenameDegree (p : MvPolynomial α ℤ) :
    (rename e p).totalDegree = p.totalDegree := by
  refine le_antisymm (totalDegree_rename_le e p) (Finset.sup_le fun m hm => ?_)
  have hs : m.mapDomain e ∈ (rename e p).support := by
    rw [mem_support_iff, coeff_rename_mapDomain e e.injective]
    exact mem_support_iff.mp hm
  exact (markedDegreeMap e m).symm.trans_le (le_totalDegree hs)

private theorem markedOutside (p : MvPolynomial α ℤ) (m : (Fin g ⊕ T) →₀ ℕ)
    (hm : m ∉ Set.range (Finsupp.mapDomain e : (α →₀ ℕ) → (Fin g ⊕ T) →₀ ℕ)) :
    (rename e p).coeff m = 0 :=
  coeff_rename_eq_zero e p m (fun u h => (hm ⟨u,h⟩).elim)

theorem rename_clearMarked (c r : ℕ) (f : MvPolynomial α ℤ) :
    rename e (clearMarked c r f) = clearMarked c r (rename e f) := by
  ext m
  by_cases hm : m ∈ Set.range (Finsupp.mapDomain e : (α →₀ ℕ) → (Fin g ⊕ T) →₀ ℕ)
  · obtain ⟨u,rfl⟩ := hm
    rw [coeff_rename_mapDomain e e.injective, clearMarked_coeff, clearMarked_coeff,
      coeff_rename_mapDomain e e.injective, markedDegreeMap]
  · rw [markedOutside e _ m hm, clearMarked_coeff, markedOutside e _ m hm, zero_mul]

/-- The embedding lands in the quotient coordinates. No choice of a variable
in the source, or of an inverse to the embedding, is needed. -/
theorem n15RenameClearMarked (c r : ℕ) (f : MvPolynomial α ℤ) :
    let p := clearMarked c r (rename e f)
    rename e (clearMarked c r f) = p ∧
    (∀ m : α →₀ ℕ, p.coeff (m.mapDomain e) =
      f.coeff m * (c : ℤ) ^ (r - m.sum (fun _ n => n))) ∧
    (∀ m : (Fin g ⊕ T) →₀ ℕ,
      m ∉ Set.range (Finsupp.mapDomain e : (α →₀ ℕ) → (Fin g ⊕ T) →₀ ℕ) →
      p.coeff m = 0) ∧
    p.support = (clearMarked c r f).support.image (Finsupp.mapDomain e) ∧
    p.totalDegree = (clearMarked c r f).totalDegree ∧
    (0 < c → f ≠ 0 → f.totalDegree ≤ r →
      p.support = f.support.image (Finsupp.mapDomain e) ∧ p ≠ 0 ∧
      p.totalDegree = f.totalDegree ∧ p.totalDegree ≤ r) := by
  intro p
  have eq : rename e (clearMarked c r f) = p := rename_clearMarked e c r f
  refine ⟨eq,?_⟩
  rw [← eq]
  refine ⟨?_,markedOutside e _,support_rename_of_injective e.injective,
    markedRenameDegree e _,?_⟩
  · intro m
    rw [coeff_rename_mapDomain e e.injective, clearMarked_coeff]
  · intro hc hf hr
    obtain ⟨hs,hn,hd,hle⟩ := clearMarked_preserves hc f hf hr
    rw [support_rename_of_injective e.injective, hs, markedRenameDegree]
    refine ⟨rfl,fun h => hn ?_,hd,hle⟩
    exact rename_injective (R := ℤ) e e.injective (h.trans (map_zero _).symm)

#print axioms rename_clearMarked
#print axioms n15RenameClearMarked
end Q484.N15
