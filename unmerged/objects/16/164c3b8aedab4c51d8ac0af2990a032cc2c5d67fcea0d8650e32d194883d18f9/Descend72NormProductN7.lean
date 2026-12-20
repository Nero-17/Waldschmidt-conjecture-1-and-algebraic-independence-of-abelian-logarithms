import Q484.CrystalFull.Descend72NormDistinctN7

namespace Q484.CrystalFull

theorem descend72NormProductN7 {R B K k n : Type*} [CommRing R] [CommRing B]
    [Field K] [Field k] [Algebra R B] [Algebra R K] [Fintype n] [DecidableEq n]
    (b : Module.Basis n R B) (φ : n → B →ₐ[R] K) (inj : Function.Injective φ)
    (x : Fin 3 → B) (s : R →+* k)
    (u : n → K) (hu : ∀ i, u i ≠ 0)
    (v : Fin 3 → n → K) (hv : ∀ a i, φ i (x a) = u i * v a i)
    (hz : ∀ i, v 0 i ≠ 0) :
    let M : Fin 3 → Matrix n n R := fun a => LinearMap.toMatrix b b (Algebra.lmul R B (x a))
    (∀ a, algebraMap R K (M a).det = (∏ i, u i) * ∏ i, v a i) ∧
    (∀ a, s (M a).det = ((M a).map s).det) ∧
    algebraMap R K (M 0).det ≠ 0 ∧
    ∀ a, algebraMap R K (M a).det / algebraMap R K (M 0).det =
      ∏ i, v a i / v 0 i := by
  intro M
  obtain ⟨h,hs,hr⟩ := descend72NormEvalSplitN7 b φ x s (descend72NormDistinctN7 b φ inj)
  have nz : algebraMap R K (M 0).det ≠ 0 := by
    rw [h 0]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [hv]
    exact mul_ne_zero (hu i) (hz i)
  refine ⟨?_, hs, nz, ?_⟩
  · intro a
    rw [h a]
    simp only [hv, Finset.prod_mul_distrib]
  · intro a
    rw [hr a nz]
    apply Finset.prod_congr rfl
    intro i _
    rw [hv, hv, mul_div_mul_left _ _ (hu i)]

#print axioms descend72NormProductN7
end Q484.CrystalFull
