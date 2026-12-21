import JActualGridNextU09
namespace JTShiftGeom
theorem two_shear_all_tests_good {R V S I J : Type*}
    [CommRing R] [AddCommGroup V] [Module R V]
    [Fintype R] [Fintype V] [Fintype S] [DecidableEq R] [DecidableEq V]
    [Fintype I] [Fintype J] (u₁ u₂ : V)
    (bad₁ : I → Finset (R × V)) (bad₂ : J → Finset (R × V))
    (h : ((∑ i, (bad₁ i).card) + (∑ j, (bad₂ j).card)) *
      Fintype.card S < Fintype.card (R × V × S)) :
    ∃ (x : R) (v : V) (s : S),
      (∀ i, (x, v + x • u₁) ∉ bad₁ i) ∧
      (∀ j, (x, v + x • u₂) ∉ bad₂ j) ∧
      (actualSampleShear u₁).symm ((x, v + x • u₁), s) = (x, v, s) ∧
      (actualSampleShear u₂).symm ((x, v + x • u₂), s) = (x, v, s) := by
  classical
  let b₁ := Finset.univ.biUnion bad₁
  let b₂ := Finset.univ.biUnion bad₂
  have h₁ : b₁.card ≤ ∑ i, (bad₁ i).card := Finset.card_biUnion_le
  have h₂ : b₂.card ≤ ∑ j, (bad₂ j).card := Finset.card_biUnion_le
  have htotal : (b₁.card + b₂.card) * Fintype.card S < Fintype.card (R × V × S) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add h₁ h₂)) h
  obtain ⟨x, v, s, hx₁, hx₂, inv⟩ :=
    actual_two_shear_good (S := S) u₁ u₂ b₁ b₂ htotal
  refine ⟨x, v, s, ?_, ?_, inv⟩
  · intro i hi
    exact hx₁ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
  · intro j hj
    exact hx₂ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
end JTShiftGeom
