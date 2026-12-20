import Q484.AddChange.Pivot
import Q484.Curve.EllipticProjective

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.Main Q484.Curve WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency true

variable {K F : Type} [Field K] [NormedField F] [Algebra K F] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) (y : A.pointsOver F)

theorem vectorProjectiveModel (P : Fin 3 → F) (i : Fin 3)
    (hi : inChart (L := F) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i)
    (coord : ∀ j, P j = P i * affineCoord (L := F) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (hz : P 2 ≠ 0) :
    ∃ hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
      pivotRatios (A := A) (F := F) e 2 y hy = ![P 0 / P 2, P 1 / P 2, 1] := by
  have hn : affineCoord (L := F) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi 2 ≠ 0 :=
    right_ne_zero_of_mul ((coord 2) ▸ hz : P i * affineCoord (L := F) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi 2 ≠ 0)
  have hy := (affineCoord_ne (L := F) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi 2).mp hn
  refine ⟨hy,?_⟩
  have h (j : Fin 3) : pivotRatios (A := A) (F := F) e 2 y hy j = P j / P 2 := by
    unfold pivotRatios
    refine (chartEval (X := A.variety) (L := F) e 2 y.toMul hy j).trans ?_
    change affineCoord (L := F) (K := K) (I := Fin 3) (y.toMul.left ≫ e) 2 hy j = _
    apply (eq_div_iff hz).mpr
    rw [mul_comm,coord 2,mul_assoc,← affineCoord_mul (L := F) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i 2 hi hy j]
    exact (coord j).symm
  funext j
  rw [h]
  fin_cases j
  · rfl
  · rfl
  · exact div_self hz

theorem vectorProjectiveAffine [DecidableEq F] (W : WeierstrassCurve.Projective F)
    [W.IsElliptic] (P : ellipticTriple W) (hz : P.val 2 ≠ 0) (x y₀ : F)
    (hxy : W.toAffine.Nonsingular x y₀)
    (point : tripleToAffine W P = .some x y₀ hxy)
    (i : Fin 3) (hi : inChart (L := F) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i)
    (coord : ∀ j, P.val j = P.val i * affineCoord (L := F) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j) :
    ∃ hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
      pivotRatios (A := A) (F := F) e 2 y hy = ![x,y₀,1] := by
  change Point.toAffine W P.val = _ at point
  rw [Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff W _).mpr P.property) hz,
    WeierstrassCurve.Affine.Point.some.injEq] at point
  obtain ⟨hy,he⟩ := vectorProjectiveModel (A := A) (F := F) e y P.val i hi coord hz
  exact ⟨hy,by rw [he,point.1,point.2]⟩

#print axioms vectorProjectiveModel
#print axioms vectorProjectiveAffine
end Q484.HeightFull
