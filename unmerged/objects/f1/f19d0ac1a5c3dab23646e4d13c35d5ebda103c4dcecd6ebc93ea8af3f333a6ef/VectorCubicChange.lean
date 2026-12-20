import Q484.HeightFull.VectorPlaneTriple
import Q484.Height.WeierstrassAction
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.AddGraph Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Curve Q484.Height WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

theorem vectorCubicChange {K F L : Type} [Field K] [NormedField F] [NormedField L]
    [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [DecidableEq F] [DecidableEq L] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] [(W.baseChange L).IsElliptic]
    (y : A.pointsOver F) (P : ellipticTriple W) (Q : ellipticTriple (W.baseChange L))
    (hp : Normalized (L := F) (K := K) (I := Fin 3) (y.toMul.left ≫ e) P.val)
    (hq : Normalized (L := L) (K := K) (I := Fin 3)
      ((changeArrow (IsScalarTower.toAlgHom K F L) ≫ y.toMul).left ≫ e) Q.val) :
    weierstrassBasePoint W L (tripleToAffine W P) = tripleToAffine (W.baseChange L) Q := by
  let σ := IsScalarTower.toAlgHom K F L
  have hz : Q.val 2 ≠ 0 ↔ P.val 2 ≠ 0 :=
    (hq.mem 2).trans ((change_mem σ (e ⁻¹ᵁ U K 2) y.toMul).trans (hp.mem 2).symm)
  change weierstrassBasePoint W L (Point.toAffine W P.val) = Point.toAffine (W.baseChange L) Q.val
  by_cases hn : P.val 2 = 0
  · have he : Q.val 2 = 0 := by_contra fun h => hz.mp h hn
    rw [Point.toAffine_of_Z_eq_zero hn,Point.toAffine_of_Z_eq_zero he,map_zero]
  have hm := hz.mpr hn
  have hc (j : Fin 3) : algebraMap F L (P.val j / P.val 2) = Q.val j / Q.val 2 := by
    have hx := hp.chart 2 ((hp.mem 2).mp hn) j
    have hy := hq.chart 2 ((hq.mem 2).mp hm) j
    rw [hx,hy,mul_div_cancel_left₀ _ hn,mul_div_cancel_left₀ _ hm]
    have h := change_eval σ (e ⁻¹ᵁ U K 2) y.toMul ((hp.mem 2).mp hn) ((hq.mem 2).mp hm)
      (e.app (U K 2) (sectionEquiv K 2 (ratio K 2 j)))
    exact (congrArg σ (chartEval (X := A.variety) (L := F) e 2 y.toMul
      ((hp.mem 2).mp hn) j).symm).trans (h.trans
      (chartEval (X := A.variety) (L := L) e 2 (changeArrow σ ≫ y.toMul) ((hq.mem 2).mp hm) j))
  rw [Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff W _).mpr P.property) hn,
    Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff (W.baseChange L) _).mpr Q.property) hm]
  unfold weierstrassBasePoint WeierstrassCurve.Affine.Point.baseChange
  erw [WeierstrassCurve.Affine.Point.map_some,WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hc 0,hc 1⟩

#print axioms vectorCubicChange
end Q484.HeightFull
