import Q484.Crystal.ExceptionNeroFirstCMShiftLevelRawN7
import Q484.Crystal.ExceptionNeroFirstCMShiftTwoRepsN7

namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 5200000
set_option backward.isDefEq.respectTransparency true

theorem firstCMShiftActualRawN7 {O R : Type} [CommRing O] [CommRing R] [Algebra O R]
    (T : Module.End O (O × O)) (ζ : R) (hz : ζ^2+ζ+1=0)
    [(firstCMCurve ζ).IsElliptic] (n : ℕ) (hn : (3:R)^n=0) :
    let W := firstCMCurve ζ
    let F := Classical.choose (firstCMShiftReal ζ hz)
    (algebraMap O R (T (1,0)).1,algebraMap O R (T (1,0)).2) =
      traceAffineCoords W W F () () (1,0) →
    (algebraMap O R (T (0,1)).1,algebraMap O R (T (0,1)).2) =
      traceAffineCoords W W F () () (0,1) →
    firstCMShiftRawN7 (LinearEquiv.refl O (O × O)) T ζ hz n hn := by
  intro W F h₀ h₁
  let j : (O × O) →ₛₗ[algebraMap O R] (R × R) :=
    { toFun := fun x => (algebraMap O R x.1, algebraMap O R x.2)
      map_add' := by
        intro x y
        exact Prod.ext (map_add (algebraMap O R) x.1 y.1) (map_add (algebraMap O R) x.2 y.2)
      map_smul' := by
        intro a x
        exact Prod.ext (map_mul (algebraMap O R) a x.1) (map_mul (algebraMap O R) a x.2) }
  let X := traceTransportBasis W
  let e := curveCechForms R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
  let c := X.equiv.trans e
  let Y := kahlerChartSquare R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
  have act (p : R × R) : c (traceAffineCoords W W F () () p) = F.classes () () (c p) := by
    change e (X.equiv (X.equiv.symm (F.homologyMap () () (X.equiv p)))) = _
    exact (congrArg e (X.equiv.apply_symm_apply _)).trans
      (e.apply_symm_apply (F.classes () () (c p)))
  obtain ⟨r₀,r₁⟩ := firstCMShiftRepsN7 X c
  have v₀ : c (1,0) = firstPDMk Y X.ω :=
    (congrArg c (c.symm_apply_apply (1,0))).symm.trans r₀.symm
  have v₁ : c (0,1) = firstPDMk Y X.η :=
    (congrArg c (c.symm_apply_apply (0,1))).symm.trans r₁.symm
  refine ⟨R × R,inferInstance,inferInstance,j,c,?_,?_,?_,?_⟩
  · exact (congrArg c h₀).trans ((act (1,0)).trans (congrArg (F.classes () ()) v₀))
  · exact (congrArg c h₁).trans ((act (0,1)).trans (congrArg (F.classes () ()) v₁))
  · have h : j (1,0) = (1,0) := Prod.ext (map_one (algebraMap O R)) (map_zero (algebraMap O R))
    exact h.trans (c.symm_apply_apply (1,0)).symm
  · have h : j (0,1) = (0,1) := Prod.ext (map_zero (algebraMap O R)) (map_one (algebraMap O R))
    exact h.trans (c.symm_apply_apply (0,1)).symm

#print axioms firstCMShiftActualRawN7
end Q484.Crystal.NeroFirstCopy
