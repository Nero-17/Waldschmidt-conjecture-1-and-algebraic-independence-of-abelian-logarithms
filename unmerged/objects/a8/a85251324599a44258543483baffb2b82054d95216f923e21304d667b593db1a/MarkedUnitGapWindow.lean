import Q484.HeightFull.MarkedUnitCoverChoice

namespace Q484.Height.MarkedUnit
variable {B : Type*} [AddCommGroup B]

def columnGaps (T : Set B) (d : Fin 4 → B) : Set B :=
  {z | ∃ i j, i ≠ j ∧ ∃ s ∈ T, ∃ t ∈ T, d i - s - (d j - t) = z}

def windowGaps (T : Set B) (d : Fin 4 → B) : Set B :=
  columnGaps T d ∪ columnGaps T (fun i => d i + d i)

theorem columnGaps_finite {T : Set B} (hT : T.Finite) (d : Fin 4 → B) :
    (columnGaps T d).Finite := by
  have hf := (Set.finite_range d).image2 (fun u v => u - v) hT
  apply (hf.image2 (fun u v => u - v) hf).subset
  rintro z ⟨i,j,_,s,hs,t,ht,rfl⟩
  exact ⟨_,⟨_,⟨i,rfl⟩,_,hs,rfl⟩,_,⟨_,⟨j,rfl⟩,_,ht,rfl⟩,rfl⟩

theorem windowGaps_finite {T : Set B} (hT : T.Finite) (d : Fin 4 → B) :
    (windowGaps T d).Finite :=
  (columnGaps_finite hT d).union (columnGaps_finite hT _)

theorem columnGaps_nonzero {T : Set B} {d : Fin 4 → B} (hd : Separated T d) :
    0 ∉ columnGaps T d := by
  rintro ⟨i,j,hij,s,hs,t,ht,h⟩
  have e : d i + t = d j + s := by
    rw [← sub_eq_zero, show d i + t - (d j + s) = d i - s - (d j - t) by abel,h]
  apply hij
  apply hd (d i + t)
  · rwa [add_sub_cancel_left]
  · rwa [e,add_sub_cancel_left]

theorem windowGaps_nonzero {T : Set B} {d : Fin 4 → B} (hd : Separated T d)
    (hd₂ : Separated T (fun i => d i + d i)) : 0 ∉ windowGaps T d :=
  fun h => h.elim (columnGaps_nonzero hd) (columnGaps_nonzero hd₂)

theorem marked_unit_gap_window (T : Set B) (d : Fin 4 → B) (Bad : B → Prop)
    (sep : ∀ u v, Bad u → Bad v → u - v ∉ windowGaps T d) (x y : B) :
    ∃ k, ∀ t ∈ T, ¬ Bad (x - d k + t) ∧ ¬ Bad (y - d k + t) ∧
      ¬ Bad (x + y - (d k + d k) + t) := by
  classical
  have avoid (f : Fin 4 → B) (sub : columnGaps T f ⊆ windowGaps T d) (z : B) :
      ∃ i, ∀ j, j ≠ i → ∀ t ∈ T, ¬ Bad (z - f j + t) := by
    by_cases he : ∃ i, ∃ s ∈ T, Bad (z - f i + s)
    · obtain ⟨i,s,hs,h⟩ := he
      refine ⟨i, fun j hj t ht h' => sep _ _ h h' (sub ?_)⟩
      exact ⟨j,i,hj,t,ht,s,hs,by abel⟩
    exact ⟨0,fun j _ t ht h => he ⟨j,t,ht,h⟩⟩
  obtain ⟨i,hi⟩ := avoid d (fun _ h => Or.inl h) x
  obtain ⟨j,hj⟩ := avoid d (fun _ h => Or.inl h) y
  obtain ⟨k,hk⟩ := avoid (fun i => d i + d i) (fun _ h => Or.inr h) (x+y)
  obtain ⟨l,u,v,w⟩ := (by decide : ∀ i j k : Fin 4,
    ∃ l : Fin 4, l ≠ i ∧ l ≠ j ∧ l ≠ k) i j k
  exact ⟨l,fun t ht => ⟨hi l u t ht,hj l v t ht,hk l w t ht⟩⟩

#print axioms marked_unit_gap_window
#print axioms windowGaps_nonzero
#print axioms windowGaps_finite
end Q484.Height.MarkedUnit
