import JActualGridNextU09
namespace JTShiftGeom

theorem uniform_degree_shear {R V S : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (D : ℕ) (threshold : ℕ → ℕ)
    (available : ℕ → ℕ → ((R × V × S) ≃ (R × V × S)) → Prop)
    (realize : ∀ d ≤ D, ∀ p ≥ threshold d, p.Prime →
      ∀ u : V, available d p (actualShear u)) :
    ∃ bound, ∀ p ≥ bound, p.Prime → ∀ d ≤ D, ∀ u w : V,
      available d p ((actualShear u).trans (actualShear w)) ∧
      ∀ (x : R) (v : V) (s : S),
        ((actualShear u).trans (actualShear w)) (x,v,s) =
          (x, v + x • (u+w), s) := by
  refine ⟨(Finset.range (D+1)).sup threshold, ?_⟩
  intro p hp hprime d hd u w
  have hdp : threshold d ≤ p :=
    (Finset.le_sup (f := threshold) (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))).trans hp
  simp only [actualShear_trans]
  exact ⟨realize d hd p hdp hprime (u+w), fun _ _ _ => rfl⟩

end JTShiftGeom
