import JSNRankMW
namespace Q484
theorem representativeCover {ι : Type*} (reps good : Set ι) :
    reps ∩ good ∪ (reps \ good) = reps := by
  ext i
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
  tauto
theorem allRepresentativeDisks {ι X : Type*} (reps good : Set ι)
    (disk : ι → Set X) (P : ι → X → Prop)
    (hg : ∀ i ∈ reps ∩ good, ∀ x ∈ disk i, P i x)
    (hb : ∀ i ∈ reps \ good, ∀ x ∈ disk i, P i x) :
    ∀ i ∈ reps, ∀ x ∈ disk i, P i x := by
  intro i hi
  rw [← representativeCover reps good] at hi
  exact Or.elim hi (hg i) (hb i)
end Q484
