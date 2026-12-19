import Q484.CrystalFull.Descend72NormTriple23

namespace Q484.CrystalFull

noncomputable section

private def normChangeBasis23 {R B n : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [Fintype n] [DecidableEq n] (b c : Module.Basis n R B) :
    (Matrix n n R)ˣ where
  val := LinearMap.toMatrix b c (LinearMap.id : B →ₗ[R] B)
  inv := LinearMap.toMatrix c b (LinearMap.id : B →ₗ[R] B)
  val_inv := by
    rw [← LinearMap.toMatrix_comp]
    simp
  inv_val := by
    rw [← LinearMap.toMatrix_comp]
    simp

/-- Independent source and target bases suffice to compare all three norms. -/
theorem descend72NormBasis23 {R B K n : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [Field K] [Fintype n] [DecidableEq n]
    (b source target : Module.Basis n R B) (x : Fin 3 → B) (s : R →+* K) :
    let before := fun i => (LinearMap.toMatrix b b (Algebra.lmul R B (x i))).det
    let after := fun i => (LinearMap.toMatrix source target (Algebra.lmul R B (x i))).det
    ∃ d : Rˣ, (∀ i, after i = (d : R) * before i) ∧
      (∀ i j, after i * before j = before i * after j) ∧
      (s (before 0) ≠ 0 → s (after 0) ≠ 0 ∧
        s (after 1) / s (after 0) = s (before 1) / s (before 0) ∧
        s (after 2) / s (after 0) = s (before 2) / s (before 0)) := by
  intro before after
  have changeBasis (i : Fin 3) :
      (normChangeBasis23 b target : Matrix n n R) *
        LinearMap.toMatrix b b (Algebra.lmul R B (x i)) *
        (normChangeBasis23 source b : Matrix n n R) =
      LinearMap.toMatrix source target (Algebra.lmul R B (x i)) := by
    change LinearMap.toMatrix b target (LinearMap.id : B →ₗ[R] B) *
      LinearMap.toMatrix b b (Algebra.lmul R B (x i)) *
      LinearMap.toMatrix source b (LinearMap.id : B →ₗ[R] B) = _
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    simp
  have h := descend72NormTriple23 b x (normChangeBasis23 b target)
    (normChangeBasis23 source b) s
  simpa only [before, after, changeBasis] using h

#print axioms descend72NormBasis23
end
end Q484.CrystalFull
