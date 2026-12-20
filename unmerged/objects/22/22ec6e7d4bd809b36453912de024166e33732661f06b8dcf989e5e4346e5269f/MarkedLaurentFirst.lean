import Q484.HeightComplex.MarkedArchLaurent
namespace Q484.Height.FW
open scoped Classical

theorem partialLaurent_first {P : Periods} {S : Finset ℂ} {c : Index → ℂ} {z : ℂ} :
    partialLaurent P S c z 1 =
      c none + ∑ u ∈ S.erase 0, c (some (u,0)) * poleTerm P u 0 z := by
  have ht : terms S 1 = insert none ((S.erase 0).image (fun u => some (u,0))) := by
    ext i
    rcases i with _ | ⟨u,j⟩
    · simp [terms]
    · cases j <;> simp [terms]
  unfold partialLaurent
  rw [ht, Finset.sum_insert (by simp), Finset.sum_image (by
    intro x _ y _ h
    exact congrArg Prod.fst (Option.some.inj h))]
  simp [normalized, order, poleTerm, seed]

#print axioms partialLaurent_first
end Q484.Height.FW
