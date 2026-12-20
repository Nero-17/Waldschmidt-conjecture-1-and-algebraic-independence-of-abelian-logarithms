import Q484.Crystal.ExceptionDeuringAffineTargetN7
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency true
theorem firstDeuringAffineRealN7 {R K M U V W L : Type}
    [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field M] [Algebra R M] [Algebra K M] [Field L] [Algebra R L]
    [CommRing U] [Algebra R U] [CommRing V] [CommRing W]
    (C Z : WeierstrassCurve.Affine R)
    (i : C.CoordinateRing →ₐ[R] M) (A : Subalgebra R M) (ri : i.range = A)
    (v : A →ₐ[R] L) (u : C.CoordinateRing →+* U)
    (m : (Z.map (algebraMap R K)).FunctionField →ₐ[K] M)
    (a : Z.CoordinateRing →ₐ[R] U) (j : U →ₐ[R] M)
    (inj : Function.Injective j) (gen : ∀ x, j (u x) = i x)
    (hj : ∀ x, j (a x) = m (algebraMap (Z.map (algebraMap R K)).CoordinateRing
      (Z.map (algebraMap R K)).FunctionField ((traceCurveExtension Z K).affine x)))
    (g : U →+* V) (h : W →+* V) (readV : V →+* L)
    (hc : ∀ o, readV (g (u (algebraMap R C.CoordinateRing o))) = algebraMap R L o)
    (hx : ∀ d : A, i (traceFrobX C) = d.val → readV (g (u (traceFrobX C))) = v d)
    (hy : ∀ d : A, i (traceFrobY C) = d.val → readV (g (u (traceFrobY C))) = v d)
    (w : Fin 2 → W) (b c : Fin 2 → A)
    (unit : ∀ l, v (b l) ≠ 0)
    (gx : (b 0).val * m (traceGenericX (Z.map (algebraMap R K))) = (c 0).val)
    (gy : (b 1).val * m (traceGenericY (Z.map (algebraMap R K))) = (c 1).val)
    (special : ∀ l, v (b l) * readV (h (w l)) = v (c l)) :
    readV (g (a (traceFrobX Z))) = readV (h (w 0)) ∧
    readV (g (a (traceFrobY Z))) = readV (h (w 1)) := by
  obtain ⟨ex, ey⟩ := firstDeuringAffineTargetN7 Z m a j hj
  refine firstDeuringAffineFractionsN7 C i A ri v u j.toRingHom inj gen
    g h readV hc hx hy ![a (traceFrobX Z), a (traceFrobY Z)] w c b unit
    ?_ special
  intro l
  fin_cases l
  · change (b 0).val * j (a (traceFrobX Z)) = (c 0).val
    rw [ex]
    exact gx
  · change (b 1).val * j (a (traceFrobY Z)) = (c 1).val
    rw [ey]
    exact gy
#print axioms firstDeuringAffineRealN7
end Q484.Crystal.NeroFirstCopy
