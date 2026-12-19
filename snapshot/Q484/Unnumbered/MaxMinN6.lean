import Q484.Unnumbered.StrongMinN6

namespace Q484.Unnumbered

theorem maxMinN6 {I Y : Type} [Fintype I] [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    (f : Y → I → ℝ) (hc : ∀ i, Continuous (fun y => f y i))
    (hb : ∀ i, BddBelow (Set.range fun y => f y i))
    (hm : ∀ u v, ∃ w, ∀ i, f w i ≤ (f u i + f v i)/2 - dist u v ^ 2 / 4)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ y, ∀ i, f y i ≤ ε) : ∃ y, ∀ i, f y i ≤ 0 := by
  classical
  by_cases h : Nonempty I
  · letI : Nonempty I := h
    let F : Y → ℝ := fun y => ⨆ i, f y i
    have leF (y : Y) (i : I) : f y i ≤ F y :=
      le_ciSup (Set.finite_range (f y)).bddAbove i
    have hF : Continuous F := by
      let j := Classical.choice h
      have aux (s : Finset I) : ∃ g : Y → ℝ, Continuous g ∧
          ∀ y t, g y ≤ t ↔ f y j ≤ t ∧ ∀ i ∈ s, f y i ≤ t := by
        induction s using Finset.induction_on with
        | empty => exact ⟨fun y => f y j, hc j, by simp⟩
        | @insert i s _ ih =>
          obtain ⟨g, hg, he⟩ := ih
          refine ⟨fun y => max (f y i) (g y), (hc i).max hg, ?_⟩
          intro y t
          simp only [max_le_iff, he, Finset.forall_mem_insert]
          tauto
      obtain ⟨g, hg, he⟩ := aux Finset.univ
      have eq : F = g := by
        funext y
        have hall := (he y (g y)).mp le_rfl
        exact le_antisymm (ciSup_le (fun i => hall.2 i (Finset.mem_univ i)))
          ((he y (F y)).mpr ⟨leF y j, fun i _ => leF y i⟩)
      exact eq.symm ▸ hg
    have lower : BddBelow (Set.range F) := by
      obtain ⟨i⟩ := h
      obtain ⟨a, ha'⟩ := hb i
      refine ⟨a, ?_⟩
      rintro _ ⟨y, rfl⟩
      exact le_trans (ha' (Set.mem_range_self y)) (leF y i)
    have mid : ∀ u v, ∃ w, F w ≤ (F u + F v)/2 - dist u v ^ 2 / 4 := by
      intro u v
      obtain ⟨w, hw⟩ := hm u v
      refine ⟨w, ciSup_le (fun i => (hw i).trans ?_)⟩
      exact sub_le_sub (div_le_div_of_nonneg_right (add_le_add (leF u i) (leF v i)) (by norm_num)) le_rfl
    obtain ⟨b, hmin⟩ := strongMinN6 F hF lower mid
    refine ⟨b, fun i => (leF b i).trans ?_⟩
    by_contra! hp
    obtain ⟨y, hy⟩ := ha (F b / 2) (half_pos hp)
    exact (not_lt_of_ge ((hmin y).trans (ciSup_le hy))) (half_lt_self hp)
  · exact ⟨Classical.arbitrary Y, fun i => (h ⟨i⟩).elim⟩

end Q484.Unnumbered
