import Q484.Crystal.ExceptionNeroFirstCMShiftFormsBackN7
import Q484.Crystal.ExceptionNeroFirstCMShiftReadRowsN7

namespace Q484.Crystal.NeroFirstCopy
open KaehlerDifferential
set_option maxHeartbeats 5200000
set_option backward.isDefEq.respectTransparency false

theorem firstCMShiftLatticeReadN7 {R H : Type} [CommRing R] [AddCommGroup H] [Module R H]
    (ζ : R) (hz : ζ^2+ζ+1=0) [(firstCMCurve ζ).IsElliptic]
    (n : ℕ) (hn : (3:R)^n=0) (A : Matrix (Fin 2) (Fin 2) R) (U : Module.End R H) :
    let W := firstCMCurve ζ
    let F := Classical.choose (firstCMShiftReal ζ hz)
    let Y := kahlerChartSquare R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
    ∀ c : H ≃ₗ[R] Y.H1,
    let b₀ := ((traceTransportBasis W).equiv.trans
      (curveCechForms R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W))).trans c.symm
    (∀ z : LinearMap.ker Y.next,
      c (U (c.symm (firstPDMk Y z))) = firstPDMk Y (F.cycles () () z)) →
    A = traceTransportRowMatrix (b₀.symm.toLinearMap.comp (U.comp b₀.toLinearMap)) →
    firstCMShiftReadN7 ζ hz n hn A := by
  intro W F Y c b₀ act rows
  intro P Q S e b
  let E := pdChartEquiv P Q S
  let g := E.trans c.symm
  let u := g.symm.toLinearMap.comp (U.comp g.toLinearMap)
  refine ⟨u,?_,?_⟩
  · intro z
    obtain ⟨v,hv,he⟩ := ChartSquare.compare_mk (pdChartComparison P Q S) z
    obtain ⟨w,hw,ew⟩ := firstCMFormsBack P Q S (F.cycles () () v)
    refine ⟨w,?_,?_⟩
    · change ((P.forms w.val.1.1,Q.forms w.val.1.2),w.val.2) = F.oneMap () () v.val at hw
      rw [hv] at hw
      exact hw
    · apply E.injective
      change E (E.symm (c (U (c.symm (E (firstPDMk (pdChartSquare P Q S) z)))))) =
        E (firstPDMk (pdChartSquare P Q S) w)
      have ev : E (firstPDMk (pdChartSquare P Q S) z) = firstPDMk Y v := he
      rw [LinearEquiv.apply_symm_apply,ev,act]
      exact ew.symm
  · rw [rows]
    apply congrArg traceTransportRowMatrix
    apply LinearMap.ext
    intro x
    have eb (y : R × R) : g (b y) = b₀ y := by
      change c.symm (E (E.symm _)) = _
      rw [LinearEquiv.apply_symm_apply]
      rfl
    change b₀.symm (U (b₀ x)) = b.symm (g.symm (U (g (b x))))
    apply b₀.injective
    rw [LinearEquiv.apply_symm_apply,← eb (b.symm _),LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply,eb]

#print axioms firstCMShiftLatticeReadN7
end Q484.Crystal.NeroFirstCopy

