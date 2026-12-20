import Q484.HeightFull.MarkedUnitFiniteWindows
namespace Q484.Height.MarkedUnit
variable {B : Type} [AddCommGroup B]

private theorem mappedGaps {E : Type} [AddCommGroup E] (ι : B →+ E)
    (T : Set B) (f : Fin 4 → B) :
    windowGaps (ι '' T) (fun i => ι (f i)) ⊆ ι '' windowGaps T f := by
  rintro z (⟨i,j,h,_,⟨s,hs,rfl⟩,_,⟨t,ht,rfl⟩,rfl⟩ |
    ⟨i,j,h,_,⟨s,hs,rfl⟩,_,⟨t,ht,rfl⟩,rfl⟩)
  · exact ⟨_,Or.inl ⟨i,j,h,s,hs,t,ht,rfl⟩,by simp only [map_sub]⟩
  · exact ⟨_,Or.inr ⟨i,j,h,s,hs,t,ht,rfl⟩,by simp only [map_sub,map_add]⟩

theorem base_windows (T : Set B) (hT : T.Finite) (hneg : ∀ x ∈ T, -x ∈ T)
    (A : B) (hA : addOrderOf A = 0) :
    ∃ (a : Fin 4 → B) (d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → B) (D : Set B),
      D.Finite ∧ 0 ∉ D ∧ ∀ (E : Type) [AddCommGroup E] (ι : B →+ E) (Bad : E → Prop),
      (∀ x ∈ D, ¬ Bad (ι x)) → (∀ x y, Bad x → Bad y → x-y ∉ ι '' D) →
      let ok := clears (ι '' T) Bad
      (∀ x, ∃ i, ok (x-ι (a i))) ∧
      (∀ i, ok (ι (a i))) ∧
      (∀ i j k l, let e := ι (d i j k l)
        ok (ι (a i)-e) ∧ ok (ι (a j)-e) ∧ ok (ι (a k)-(e+e))) ∧
      (∀ i j k x y, ∃ l, let e := ι (d i j k l)
        ok (x-e) ∧ ok (y-e) ∧ ok (x+y-(e+e))) := by
  obtain ⟨a,d,ha,ha₂,havoid,hd⟩ := fixed_window_double T hT hneg A hA
  let U := Set.range a ∪ Set.range (fun z : Fin 4 × Fin 4 × Fin 4 × Fin 4 =>
    d z.1 z.2.1 z.2.2.1 z.2.2.2)
  let V := U ∪ U.image (fun x => x+x)
  let C := U ∪ U.image2 (fun x y => x-y) V
  let gaps := windowGaps T a ∪ ⋃ i, ⋃ j, ⋃ k, windowGaps T (d i j k)
  let D := (C.image2 (fun x y => x+y) T ∪ gaps) \ {0}
  have hu : U.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hv : V.Finite := hu.union (hu.image _)
  have hc : C.Finite := hu.union (hu.image2 _ hv)
  have hg : gaps.Finite := (windowGaps_finite hT a).union
    (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
      Set.finite_iUnion fun k => windowGaps_finite hT (d i j k))
  refine ⟨a,d,D,((hc.image2 _ hT).union hg).diff,fun h => h.2 rfl,?_⟩
  intro E inst ι Bad fixed sep ok
  have good (x : B) (hx : x ∈ C) (hn : x ∉ T) : ok (ι x) := by
    rintro _ ⟨t,ht,rfl⟩
    rw [← map_add]
    exact fixed _ ⟨.inl ⟨x,hx,t,ht,rfl⟩,fun he => hn ((eq_neg_of_add_eq_zero_left he).symm ▸ hneg _ ht)⟩
  have choice (f : Fin 4 → B) (hsub : windowGaps T f ⊆ gaps)
      (h₁ : Separated T f) (h₂ : Separated T (fun i => f i + f i)) (x y : E) :
      ∃ i, ok (x-ι (f i)) ∧ ok (y-ι (f i)) ∧ ok (x+y-(ι (f i)+ι (f i))) := by
    have hs (u w : E) (hu' : Bad u) (hw : Bad w)
        (he : u-w ∈ windowGaps (ι '' T) (fun i => ι (f i))) : False := by
      obtain ⟨z,hz,ez⟩ := mappedGaps ι T f he
      exact sep u w hu' hw ⟨z,⟨.inr (hsub hz),fun h => windowGaps_nonzero h₁ h₂
        ((show z = 0 from h) ▸ hz)⟩,ez⟩
    obtain ⟨i,h⟩ := marked_unit_gap_window (ι '' T) (fun i => ι (f i)) Bad hs x y
    exact ⟨i,fun t ht => (h t ht).1,fun t ht => (h t ht).2.1,fun t ht => (h t ht).2.2⟩
  refine ⟨fun x => ?_, fun i => good _ (.inl (.inl ⟨i,rfl⟩)) (havoid i), ?_, ?_⟩
  · obtain ⟨i,hi,_⟩ := choice a (fun _ h => .inl h) ha ha₂ x x
    exact ⟨i,hi⟩
  · intro i j k l
    have he : d i j k l ∈ U := .inr ⟨(i,j,k,l),rfl⟩
    obtain ⟨h₁,h₂,h₃⟩ := (hd i j k).2.2 l
    dsimp only; simp only [← map_add, ← map_sub]
    exact ⟨good _ (.inr ⟨_,.inl ⟨i,rfl⟩,_,.inl he,rfl⟩) h₁,
      good _ (.inr ⟨_,.inl ⟨j,rfl⟩,_,.inl he,rfl⟩) h₂,
      good _ (.inr ⟨_,.inl ⟨k,rfl⟩,_,.inr ⟨_,he,rfl⟩,rfl⟩) h₃⟩
  · intro i j k
    exact choice (d i j k) (fun _ h => .inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
      ⟨j,Set.mem_iUnion.mpr ⟨k,h⟩⟩⟩)) (hd i j k).1 (hd i j k).2.1

#print axioms base_windows
end Q484.Height.MarkedUnit


