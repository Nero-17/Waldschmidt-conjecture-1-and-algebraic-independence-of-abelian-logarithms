import Q484.Crystal.ExceptionNeroFirstCMShiftCommonRowsN7
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency true
theorem firstCMShiftSeparateN7 {O K H : Type} [CommRing O] [Field K] [CharZero K]
    [Algebra O K] [AddCommGroup H] [Module K H]
    (z : O) (hz : z^2+z+1=0) [(firstCMCurve z).IsElliptic]
    (v π : K) (hv : v^2+v+1=0) [(firstCMCurve v).IsElliptic]
    (ev : algebraMap O K z = v) (hp : π^2=v-1)
    (R : ℕ → Type) [∀ n, CommRing (R n)] [∀ n, Algebra O (R n)]
    (sep : ∀ x y : O, (∀ n, algebraMap O (R n) x = algebraMap O (R n) y) → x = y)
    (u : ∀ n, R n) (hu : ∀ n, (u n)^2+u n+1=0)
    [∀ n, (firstCMCurve (u n)).IsElliptic] (eu : ∀ n, algebraMap O (R n) z = u n)
    (A : Matrix (Fin 2) (Fin 2) O)
    (red : ∀ n, A.map (algebraMap O (R n)) =
      traceAffineRows (firstCMCurve (u n)) (firstCMCurve (u n))
        (Classical.choose (firstCMShiftReal (u n) (hu n))) () ()) :
    let W := firstCMCurve v
    let P := Classical.choose (firstCMShiftCover v hv)
    ∀ (cm : H ≃ₗ[K] (curveCech K W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).homology)
      (U : Module.End K H),
    let g := (traceTransportBasis W).equiv.trans cm.symm
    A.map (algebraMap O K) = traceTransportRowMatrix
      (g.symm.toLinearMap.comp (U.comp g.toLinearMap)) →
    cm (U (g (1,0))) = P.homologyMap () () (cm (g (1,0))) ∧
    cm (U (g (0,1))) = P.homologyMap () () (cm (g (0,1))) := by
  intro W P cm U g act
  let M := traceAffineRows (firstCMCurve z) (firstCMCurve z)
    (Classical.choose (firstCMShiftReal z hz)) () ()
  have hA : A = M := by
    ext i j
    apply sep
    intro n
    exact congrArg (fun T : Matrix (Fin 2) (Fin 2) (R n) => T i j)
      ((red n).trans (firstCMShiftScalarN7 z hz (u n) (hu n) (eu n)).symm)
  have hM : M.map (algebraMap O K) = traceAffineRows W W P () () :=
    (firstCMShiftCommonRowsN7 z hz (u 0) (hu 0) v π hv (eu 0) ev hp).2
  rw [hA,hM] at act
  have eq (i j : Fin 2) := congrArg (fun T : Matrix (Fin 2) (Fin 2) K => T i j) act.symm
  have h (x : K × K) (hx : g.symm (U (g x)) = traceAffineCoords W W P () () x) :
      cm (U (g x)) = P.homologyMap () () (cm (g x)) := by
    have e : cm (g x) = (traceTransportBasis W).equiv x := cm.apply_symm_apply _
    rw [e]
    exact (traceTransportBasis W).equiv.symm.injective hx
  exact ⟨h _ (Prod.ext (eq 0 0) (eq 0 1)),h _ (Prod.ext (eq 1 0) (eq 1 1))⟩
#print axioms firstCMShiftSeparateN7
end Q484.Crystal.NeroFirstCopy