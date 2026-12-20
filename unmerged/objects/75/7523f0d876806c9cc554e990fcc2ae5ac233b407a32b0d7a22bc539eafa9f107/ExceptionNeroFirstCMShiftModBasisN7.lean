import Q484.Crystal.ExceptionNeroFirstCMShiftTwoRepsN7
import Q484.Crystal.ExceptionNeroFirstCMShiftModTwoN7

namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 7200000
set_option backward.isDefEq.respectTransparency true
theorem firstCMShiftModBasisN7 {O R L H : Type} [CommRing O] [CommRing R]
    [Algebra O R] [AddCommGroup L] [Module O L] [AddCommGroup H] [Module R H]
    (b : (O × O) ≃ₗ[O] L) (T : Module.End O L)
    (ζ : R) (hz : ζ^2+ζ+1=0) [(firstCMCurve ζ).IsElliptic]
    (n : ℕ) (hn : (3:R)^n=0) (j : L →ₛₗ[algebraMap O R] H) :
    let W := firstCMCurve ζ
    let F := Classical.choose (firstCMShiftReal ζ hz)
    let Y := kahlerChartSquare R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
    ∀ c : H ≃ₗ[R] Y.H1,
    let b₀ := ((traceTransportBasis W).equiv.trans
      (curveCechForms R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W))).trans c.symm
    c (j (T (b (1,0)))) = firstPDMk Y (F.cycles () () (traceTransportBasis W).ω) →
    c (j (T (b (0,1)))) = firstPDMk Y (F.cycles () () (traceTransportBasis W).η) →
    j (b (1,0)) = b₀ (1,0) → j (b (0,1)) = b₀ (0,1) →
    firstCMShiftReadN7 ζ hz n hn
      ((traceTransportRowMatrix (b.symm.toLinearMap.comp (T.comp b.toLinearMap))).map
        (algebraMap O R)) := by
  intro W F Y c b₀ e₀ e₁ j₀ j₁
  obtain ⟨h₀,h₁⟩ := firstCMShiftRepsN7 (traceTransportBasis W) c
  let U : Module.End R H := c.symm.toLinearMap.comp ((F.classes () ()).comp c.toLinearMap)
  have act (x : H) : c (U x) = F.classes () () (c x) := c.apply_symm_apply _
  have a₀ : c (U (b₀ (1,0))) = firstPDMk Y (F.cycles () () (traceTransportBasis W).ω) := by
    rw [act]
    exact congrArg (F.classes () ()) h₀.symm
  have a₁ : c (U (b₀ (0,1))) = firstPDMk Y (F.cycles () () (traceTransportBasis W).η) := by
    rw [act]
    exact congrArg (F.classes () ()) h₁.symm
  refine firstCMShiftModTwoN7 b T ζ hz n hn U j c (traceTransportBasis W).ω
    (traceTransportBasis W).η h₀ h₁ a₀ a₁ j₀ j₁ ?_ ?_
  · rw [j₀]
    exact c.injective (e₀.trans a₀.symm)
  · rw [j₁]
    exact c.injective (e₁.trans a₁.symm)

#print axioms firstCMShiftModBasisN7
end Q484.Crystal.NeroFirstCopy
