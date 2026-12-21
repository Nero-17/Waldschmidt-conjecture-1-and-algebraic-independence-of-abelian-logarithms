import JPack1431ShearTests
namespace JTShiftGeom
theorem two_shear_graphs_good {R V S I J : Type*}
    [CommRing R] [AddCommGroup V] [Module R V]
    [Fintype R] [Fintype V] [Fintype S] [Nonempty S] [Fintype I] [Fintype J]
    (u₁ u₂ : V) (a : I → R → V) (b : J → R → V)
    (h : Fintype.card I + Fintype.card J < Fintype.card V) :
    ∃ (x : R) (v : V) (s : S),
      (∀ i, v + x • u₁ ≠ a i x) ∧ (∀ j, v + x • u₂ ≠ b j x) ∧
      (actualSampleShear u₁).symm ((x,v+x • u₁),s) = (x,v,s) ∧
      (actualSampleShear u₂).symm ((x,v+x • u₂),s) = (x,v,s) := by
  classical
  let graph : (R → V) → Finset (R × V) := fun f => Finset.univ.image (fun x => (x, f x))
  have card (f : R → V) : (graph f).card = Fintype.card R := by
    have hi : Function.Injective (fun x : R => (x, f x)) := by
      intro x y he
      exact congrArg Prod.fst he
    exact (Finset.card_image_of_injective _ hi).trans Finset.card_univ
  have hbudget :
      ((∑ i, (graph (a i)).card) + (∑ j, (graph (b j)).card)) *
        Fintype.card S < Fintype.card (R × V × S) := by
    simp only [card, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod]
    calc
      _ = ((Fintype.card I + Fintype.card J) * Fintype.card R) * Fintype.card S := by ring
      _ < (Fintype.card V * Fintype.card R) * Fintype.card S :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h Fintype.card_pos) Fintype.card_pos
      _ = _ := by ring
  obtain ⟨x,v,s,h₁,h₂,inv⟩ := two_shear_all_tests_good (S := S) u₁ u₂
    (fun i => graph (a i)) (fun j => graph (b j)) hbudget
  refine ⟨x,v,s,?_,?_,inv⟩
  · intro i he
    exact h₁ i (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, Prod.ext rfl he.symm⟩)
  · intro j he
    exact h₂ j (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, Prod.ext rfl he.symm⟩)
end JTShiftGeom
