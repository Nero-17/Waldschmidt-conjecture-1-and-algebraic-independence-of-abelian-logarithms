import Q484.HeightComplex.PeriodTruncation
namespace Q484.Height.FW
open scoped Classical

theorem markedOrdinary (P : Periods) (S : Finset ℂ) :
    ∃ z : ℂ, ∃ δ : ℝ, 0 < δ ∧ away P S δ z := by
  let f : ↥S × (ℤ × ℤ) → ℂ := fun x => x.1.val + period P x.2
  have hex : ∃ z : ℂ, z ∉ Set.range f := by
    by_contra! h
    have eq : Set.range f = Set.univ := Set.eq_univ_of_forall h
    have hc := Set.countable_range f
    rw [eq] at hc
    haveI : Countable ℂ := Set.countable_univ_iff.mp hc
    exact not_countable (α := ℝ) (Function.Injective.countable Complex.ofReal_injective)
  obtain ⟨z,hz⟩ := hex
  obtain ⟨T,hT⟩ := hpPeriodBox P ((‖z‖ + ∑ u ∈ S, ‖u‖) + 1)
  let F := (S ×ˢ T).image (fun x => x.1 + period P x.2)
  have hn : z ∈ (F : Set ℂ)ᶜ := by
    intro h
    obtain ⟨⟨u,k⟩,hu,rfl⟩ := Finset.mem_image.mp h
    exact hz ⟨(⟨u,(Finset.mem_product.mp hu).1⟩,k),rfl⟩
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp F.finite_toSet.isClosed.isOpen_compl z hn
  refine ⟨z,min 1 r,lt_min one_pos hr,?_⟩
  intro u hu k
  by_contra! h
  have hu' : ‖u‖ ≤ ∑ v ∈ S, ‖v‖ :=
    Finset.single_le_sum (f := fun v => ‖v‖) (fun _ _ => norm_nonneg _) hu
  have hk : k ∈ T := by
    apply hT
    calc
      _ = ‖(z-u) - (z-u-period P k)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add le_rfl hu')) (h.le.trans (min_le_left _ _)))
  have hb : u + period P k ∈ Metric.ball z r := by
    rw [Metric.mem_ball,dist_comm,dist_eq_norm,← sub_sub]
    exact h.trans_le (min_le_right _ _)
  exact hball hb (Finset.mem_image.mpr ⟨(u,k),Finset.mem_product.mpr ⟨hu,hk⟩,rfl⟩)

#print axioms markedOrdinary
end Q484.Height.FW


