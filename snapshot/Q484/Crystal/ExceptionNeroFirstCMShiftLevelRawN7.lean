import Q484.Crystal.ExceptionNeroFirstCMShiftModBasisN7

namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 7200000
set_option backward.isDefEq.respectTransparency true

variable {O R L : Type} [CommRing O] [CommRing R] [Algebra O R]
    [AddCommGroup L] [Module O L]

def firstCMShiftRawN7 (b : (O × O) ≃ₗ[O] L) (T : Module.End O L)
    (ζ : R) (hz : ζ^2+ζ+1=0) [(firstCMCurve ζ).IsElliptic]
    (n : ℕ) (hn : (3:R)^n=0) : Prop :=
    let W := firstCMCurve ζ
    let F := Classical.choose (firstCMShiftReal ζ hz)
    let Y := kahlerChartSquare R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
    ∃ (H : Type) (addH : AddCommGroup H),
    letI := addH
    ∃ modH : Module R H,
    letI := modH
    ∃ (j : L →ₛₗ[algebraMap O R] H) (c : H ≃ₗ[R] Y.H1),
    let b₀ := ((traceTransportBasis W).equiv.trans
      (curveCechForms R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W))).trans c.symm
    c (j (T (b (1,0)))) = firstPDMk Y (F.cycles () () (traceTransportBasis W).ω) ∧
    c (j (T (b (0,1)))) = firstPDMk Y (F.cycles () () (traceTransportBasis W).η) ∧
    j (b (1,0)) = b₀ (1,0) ∧ j (b (0,1)) = b₀ (0,1)

theorem firstCMShiftRawReadN7 (b : (O × O) ≃ₗ[O] L) (T : Module.End O L)
    (ζ : R) (hz : ζ^2+ζ+1=0) [(firstCMCurve ζ).IsElliptic]
    (n : ℕ) (hn : (3:R)^n=0) (raw : firstCMShiftRawN7 b T ζ hz n hn) :
    firstCMShiftReadN7 ζ hz n hn
      ((traceTransportRowMatrix (b.symm.toLinearMap.comp (T.comp b.toLinearMap))).map
        (algebraMap O R)) := by
  obtain ⟨H,addH,modH,j,c,e₀,e₁,j₀,j₁⟩ := raw
  letI := addH
  letI := modH
  exact firstCMShiftModBasisN7 b T ζ hz n hn j c e₀ e₁ j₀ j₁

#print axioms firstCMShiftRawReadN7
end Q484.Crystal.NeroFirstCopy
