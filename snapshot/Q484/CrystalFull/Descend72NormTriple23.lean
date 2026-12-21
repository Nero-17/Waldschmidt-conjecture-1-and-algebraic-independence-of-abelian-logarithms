import Q484.CrystalFull.Descend72NormGlue23

namespace Q484.CrystalFull

/-- All three multiplication maps use the same finite kernel algebra,
the same basis, and the same source and target frames on the overlap. -/
theorem descend72NormTriple23 {R B K n : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [Field K] [Fintype n] [DecidableEq n]
    (b : Module.Basis n R B) (x : Fin 3 → B)
    (L P : (Matrix n n R)ˣ) (s : R →+* K) :
    let M : Fin 3 → Matrix n n R := fun a => LinearMap.toMatrix b b (Algebra.lmul R B (x a))
    let before := fun i => (M i).det
    let after := fun i => ((L : Matrix n n R) * M i * (P : Matrix n n R)).det
    ∃ d : Rˣ, (∀ i, after i = (d : R) * before i) ∧
      (∀ i j, after i * before j = before i * after j) ∧
      (s (before 0) ≠ 0 → s (after 0) ≠ 0 ∧
        s (after 1) / s (after 0) = s (before 1) / s (before 0) ∧
        s (after 2) / s (after 0) = s (before 2) / s (before 0)) := by
  intro M before after
  obtain ⟨d, scale, cross, affine⟩ := descend72NormGlue23 L P (M 0) (M 1) (M 2) s
  have h (i : Fin 3) : after i = (d : R) * before i := by
    fin_cases i
    · exact scale 0
    · exact scale 1
    · exact scale 2
  refine ⟨d, h, ?_, affine⟩
  intro i j
  rw [h i, h j]
  ring

#print axioms descend72NormTriple23
end Q484.CrystalFull
