import Q484.HeightFull.VectorProjectiveInfinity
import Q484.HeightFull.MarkedArchClassical
import Q484.HeightFull.MarkedComplexEmbed
import Q484.HeightFull.VectorCubicEquiv
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
variable {L : Type} [Field L] [Algebra L ℂ] {A : AbelianVariety L}
theorem markedSelfArchCoords (e : A.variety.left ⟶ space (Fin 3) L)
    {W : WeierstrassCurve.Affine ℂ} [W.IsElliptic] (u : A.pointsOver ℂ ≃+ W.Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (proj : ℂ →+ A.pointsOver ℂ) :
    ∃ h : (proj 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U L 1,
      pivotRatios e 1 (proj 0) h = ![0,1,0] := by
  let y := proj 0
  obtain ⟨P,hP,i,hi,hc⟩ := rep y
  rw [show y = 0 from map_zero proj,map_zero] at hP
  change Point.toAffine W P.val = 0 at hP
  have hz : P.val 2 = 0 := by
    by_contra hn
    rw [Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff W _).mpr P.property) hn] at hP
    contradiction
  have hn : P.val i ≠ 0 := by
    intro h
    apply P.property.1
    funext j
    rw [hc j,h,zero_mul]
    rfl
  have off (k : Fin 3) (hk : P.val k = 0) :
      y.toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U L k := by
    intro hm
    exact mul_ne_zero hn ((affineCoord_ne (L := ℂ) (K := L) (I := Fin 3)
      (y.toMul.left ≫ e) i hi k).mpr hm) ((hc k).symm.trans hk)

  have hx := off 0 (X_eq_zero_of_Z_eq_zero P.property.2 hz)
  have hz' := off 2 hz

  exact vectorProjectiveOrigin e y hx hz'
#print axioms markedSelfArchCoords
end Q484.HeightFull
