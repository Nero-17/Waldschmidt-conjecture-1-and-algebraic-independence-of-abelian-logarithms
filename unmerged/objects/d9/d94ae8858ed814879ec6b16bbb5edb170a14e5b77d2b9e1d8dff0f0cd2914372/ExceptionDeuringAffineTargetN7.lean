import Q484.Crystal.ExceptionDeuringAffineGeneratorsN7

namespace Q484.Crystal.NeroFirstCopy

theorem firstDeuringAffineTargetN7 {R K M U : Type} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field M] [Algebra R M]
    [Algebra K M] [CommRing U] [Algebra R U]
    (Z : WeierstrassCurve.Affine R)
    (m : (Z.map (algebraMap R K)).FunctionField →ₐ[K] M)
    (a : Z.CoordinateRing →ₐ[R] U) (j : U →ₐ[R] M)
    (hj : ∀ x, j (a x) = m (algebraMap (Z.map (algebraMap R K)).CoordinateRing
      (Z.map (algebraMap R K)).FunctionField ((traceCurveExtension Z K).affine x))) :
    j (a (traceFrobX Z)) = m (traceGenericX (Z.map (algebraMap R K))) ∧
    j (a (traceFrobY Z)) = m (traceGenericY (Z.map (algebraMap R K))) := by
  constructor
  · rw [hj, (traceCurveExtension Z K).x]
    <;> rfl
  · rw [hj, (traceCurveExtension Z K).y]
    <;> rfl

#print axioms firstDeuringAffineTargetN7
theorem firstDeuringAffineClearedN7 {R K M U : Type} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field M] [Algebra R M]
    [Algebra K M] [CommRing U] [Algebra R U]
    (Z : WeierstrassCurve.Affine R)
    (m : (Z.map (algebraMap R K)).FunctionField →ₐ[K] M)
    (a : Z.CoordinateRing →ₐ[R] U) (j : U →ₐ[R] M)
    (hj : ∀ x, j (a x) = m (algebraMap (Z.map (algebraMap R K)).CoordinateRing
      (Z.map (algebraMap R K)).FunctionField ((traceCurveExtension Z K).affine x)))
    (b c : Fin 2 → M)
    (gx : b 0 * m (traceGenericX (Z.map (algebraMap R K))) = c 0)
    (gy : b 1 * m (traceGenericY (Z.map (algebraMap R K))) = c 1) :
    ∀ l, b l * j (![a (traceFrobX Z), a (traceFrobY Z)] l) = c l := by
  obtain ⟨ex, ey⟩ := firstDeuringAffineTargetN7 Z m a j hj
  intro l
  fin_cases l
  · change b 0 * j (a (traceFrobX Z)) = c 0
    rw [ex]
    exact gx
  · change b 1 * j (a (traceFrobY Z)) = c 1
    rw [ey]
    exact gy

#print axioms firstDeuringAffineClearedN7
end Q484.Crystal.NeroFirstCopy

