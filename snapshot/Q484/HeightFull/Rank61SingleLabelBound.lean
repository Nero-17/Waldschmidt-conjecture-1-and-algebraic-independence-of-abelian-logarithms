import Q484.HeightFull.Rank61SingleWords

namespace Q484.HeightGrid
open Q484.Readout
open scoped Classical

theorem rank61SingleLabelBound {D d : ℕ} (π : Fin D → Fin d)
    (k : Fin d → ℕ) (order : ℕ) (hk : (∑ i, k i) ≤ order) :
    ((rank61Labels D (∑ i, k i)).filter (fun l => rank61Push π l = k)).card ≤
      (order+1)^D := by
  let s := (rank61Labels D (∑ i, k i)).filter (fun l => rank61Push π l = k)
  have bound (l : ↥s) (i : Fin D) : l.val i < order + 1 := by
    have hl := (Finset.mem_filter.mp l.property).1
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp hl
    have total : (∑ j, l.val j) = ∑ j, k j := by
      rw [← hw]
      exact wordIndex_sum ⟨_,w⟩
    exact Nat.lt_succ_of_le ((Finset.single_le_sum (f := l.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (total.le.trans hk))
  let encode : ↥s → Fin D → Fin (order+1) := fun l i => ⟨l.val i,bound l i⟩
  have inj : Function.Injective encode := by
    intro l m h
    exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, s] using
    Fintype.card_le_of_injective encode inj

#print axioms rank61SingleLabelBound
end Q484.HeightGrid
