import Q484.Crystal.ExceptionNeroFirstCMShiftTwoRawN7
import Q484.Crystal.ExceptionNeroFirstCMShiftLatticeModN7

namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 7200000
set_option backward.isDefEq.respectTransparency true
theorem firstCMShiftModTwoN7 {O R L H : Type} [CommRing O] [CommRing R]
    [Algebra O R] [AddCommGroup L] [Module O L] [AddCommGroup H] [Module R H]
    (b : (O × O) ≃ₗ[O] L) (T : Module.End O L)
    (ζ : R) (hz : ζ^2+ζ+1=0) [(firstCMCurve ζ).IsElliptic]
    (n : ℕ) (hn : (3:R)^n=0) (U : Module.End R H) (j : L →ₛₗ[algebraMap O R] H) :
    let W := firstCMCurve ζ
    let F := Classical.choose (firstCMShiftReal ζ hz)
    let Y := kahlerChartSquare R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
    ∀ c : H ≃ₗ[R] Y.H1,
    let b₀ := ((traceTransportBasis W).equiv.trans
      (curveCechForms R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W))).trans c.symm
    ∀ z₀ z₁ : LinearMap.ker Y.next,
    firstPDMk Y z₀ = c (b₀ (1,0)) → firstPDMk Y z₁ = c (b₀ (0,1)) →
    c (U (b₀ (1,0))) = firstPDMk Y (F.cycles () () z₀) →
    c (U (b₀ (0,1))) = firstPDMk Y (F.cycles () () z₁) →
    j (b (1,0)) = b₀ (1,0) → j (b (0,1)) = b₀ (0,1) →
    j (T (b (1,0))) = U (j (b (1,0))) → j (T (b (0,1))) = U (j (b (0,1))) →
    firstCMShiftReadN7 ζ hz n hn
      ((traceTransportRowMatrix (b.symm.toLinearMap.comp (T.comp b.toLinearMap))).map
        (algebraMap O R)) := by
  intro W F Y c b₀ z₀ z₁ h₀ h₁ e₀ e₁ j₀ j₁ t₀ t₁
  exact firstCMShiftLatticeModReadN7 b T ζ hz n hn U j c
    (firstCMShiftTwoRawN7 F () () U c b₀ z₀ z₁ h₀ h₁ e₀ e₁) j₀ j₁ t₀ t₁

#print axioms firstCMShiftModTwoN7
end Q484.Crystal.NeroFirstCopy
