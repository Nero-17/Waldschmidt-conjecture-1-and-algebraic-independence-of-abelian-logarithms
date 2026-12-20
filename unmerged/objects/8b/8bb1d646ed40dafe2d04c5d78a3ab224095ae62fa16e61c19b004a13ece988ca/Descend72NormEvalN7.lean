import Q484.CrystalFull.Descend72NormSplitN7

namespace Q484.CrystalFull

theorem descend72NormEvalN7 {R B K n : Type*} [CommRing R] [CommRing B] [Field K]
    [Algebra R B] [Algebra R K] [Fintype n] [DecidableEq n]
    (b : Module.Basis n R B) (φ : n → B →ₐ[R] K) (x : Fin 3 → B) :
    let M : Fin 3 → Matrix n n R := fun a => LinearMap.toMatrix b b (Algebra.lmul R B (x a))
    let P : Matrix n n K := fun i j => φ i (b j)
    ∀ a i j, ∑ l, P i l * algebraMap R K (M a l j) = φ i (x a) * P i j := by
  intro M P a i j
  have h := congrArg (φ i) (b.sum_repr (x a * b j))
  rw [map_sum, map_mul (φ i) (x a) (b j)] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro l _
  dsimp only [M, P]
  rw [LinearMap.toMatrix_apply, map_smul (φ i), Algebra.smul_def, mul_comm (φ i (b l))] <;> rfl

theorem descend72NormEvalSplitN7 {R B K k n : Type*} [CommRing R] [CommRing B]
    [Field K] [Field k] [Algebra R B] [Algebra R K] [Fintype n] [DecidableEq n]
    (b : Module.Basis n R B) (φ : n → B →ₐ[R] K) (x : Fin 3 → B)
    (s : R →+* k) (hp : (Matrix.of fun i j => φ i (b j)).det ≠ 0) :
    let M : Fin 3 → Matrix n n R := fun a => LinearMap.toMatrix b b (Algebra.lmul R B (x a))
    (∀ a, algebraMap R K (M a).det = ∏ i, φ i (x a)) ∧
    (∀ a, s (M a).det = ((M a).map s).det) ∧
    ∀ a, algebraMap R K (M 0).det ≠ 0 →
      algebraMap R K (M a).det / algebraMap R K (M 0).det = ∏ i, φ i (x a) / φ i (x 0) := by
  intro M
  exact descend72NormSplitN7 (algebraMap R K) s M (fun i j => φ i (b j)) hp
    (fun a i => φ i (x a)) (descend72NormEvalN7 b φ x)

#print axioms descend72NormEvalN7
#print axioms descend72NormEvalSplitN7
end Q484.CrystalFull

