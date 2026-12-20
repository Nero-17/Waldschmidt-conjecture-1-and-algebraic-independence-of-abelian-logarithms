import Q484.HeightFull.DivisionDistributionSigma

namespace Q484.Height.MarkedProjection
open SigmaPeriods
variable {A T : Type} [AddCommGroup A] [AddCommGroup T]
  {S : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ η)
  (u : ℂ →+ A) (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
  (zeroes : ∀ z, S z = 0 ↔ u z = 0) (inj : Function.Injective Λ)
  (s : A → T) (i : ℂ →+ T)

include h exactness zeroes inj in
theorem vectorSectionLift (s0 : s 0 = 0)
    (regular : ∀ z w, u z ≠ 0 → u w ≠ 0 → u (z+w) ≠ 0 →
      s (u z) + s (u w) = s (u (z+w)) -
        i (extendedZeta S Λ η (z+w) - extendedZeta S Λ η z - extendedZeta S Λ η w)) :
    ∃ l : ℂ →+ T, (∀ z, l z = s (u z) - i (extendedZeta S Λ η z)) ∧
      ∀ a, l (Λ a) = i (-η a) := by
  let f := fun z => s (u z) - i (extendedZeta S Λ η z)
  have per (z : ℂ) (a : ℤ × ℤ) : f (z+Λ a) = f z - i (η a) := by
    have hz := (exactness (Λ a)).mpr ⟨a,rfl⟩
    unfold f
    rw [map_add,hz,add_zero,h.extendedZeta_period u exactness zeroes inj,map_add,sub_add_eq_sub_sub]
  have f0 : f 0 = 0 := by simp [f,s0,h.extendedZeta_zero inj]
  have fp (a) : f (Λ a) = i (-η a) := by simpa [f0] using per 0 a
  have reg (z w : ℂ) (hz : u z ≠ 0) (hw : u w ≠ 0) (ha : u (z+w) ≠ 0) :
      f (z+w) = f z + f w := by
    have e := regular z w hz hw ha
    rw [map_sub,map_sub] at e
    unfold f
    rw [sub_add_sub_comm,e]
    abel
  have add (z w : ℂ) : f (z+w) = f z + f w := by
    by_cases hz : u z = 0
    · obtain ⟨a,rfl⟩ := (exactness _).mp hz
      rw [add_comm,per,fp,map_neg]; abel
    by_cases hw : u w = 0
    · obtain ⟨a,rfl⟩ := (exactness _).mp hw
      rw [per,fp,map_neg,sub_eq_add_neg]
    by_cases ha : u (z+w) = 0
    · have hc := (Set.countable_range Λ).union
        (Set.countable_range (fun a => Λ a - w))
      have hn : Set.range Λ ∪ Set.range (fun a => Λ a - w) ≠ Set.univ := by
        intro he
        rw [he] at hc
        letI : Uncountable ℂ := Complex.ofReal_injective.uncountable
        exact (Set.not_countable_univ (α := ℂ)) hc
      obtain ⟨r,hr⟩ := not_forall.mp (mt Set.eq_univ_of_forall hn)
      have hr₀ : u r ≠ 0 := fun e => hr (Or.inl ((exactness _).mp e))
      have hr₁ : u (w+r) ≠ 0 := by
        intro e
        obtain ⟨a,ea⟩ := (exactness _).mp e
        exact hr (Or.inr ⟨a,by change Λ a - w = r; rw [ea]; abel⟩)
      have hr₂ : u (z+(w+r)) ≠ 0 := by rw [← add_assoc,map_add,ha,zero_add]; exact hr₀
      have hv : f (z+w+r) = f (z+w) + f r := by
        obtain ⟨a,ea⟩ := (exactness _).mp ha
        rw [← ea,add_comm,per,fp,map_neg]; abel
      rw [add_assoc,reg z (w+r) hz hr₁ hr₂,reg w r hw hr₀ hr₁,← add_assoc] at hv
      exact (add_right_cancel hv).symm
    exact reg z w hz hw ha
  exact ⟨{ toFun := f, map_zero' := f0, map_add' := add },fun _ => rfl,fp⟩

#print axioms vectorSectionLift
end Q484.Height.MarkedProjection





