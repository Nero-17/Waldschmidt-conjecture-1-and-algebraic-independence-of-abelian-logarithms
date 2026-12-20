import Q484.HeightFull.ActionCDDivision
import Q484.HeightFull.FiniteKummerCD
import Q484.HeightFull.OpenImage
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Height
open Q484.HeightFull Q484.Geometry Q484.Readout WeierstrassCurve.Affine

theorem n7ActualSigmaTower {K L I : Type} [Field K] [NumberField K] [DecidableEq K]
    [Field L] [Algebra K L] [DecidableEq L] [CharZero L] [IsAlgClosed L]
    [IsGalois K L] [Algebra.IsAlgebraic K L] [Fintype I] [LinearOrder I]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic] (P : I → W.Point)
    (count : ∀ N : ℕ, N ≠ 0 → Nat.card (killedBy N (Point (W.baseChange L))) = N ^ 2)
    (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : Point (W.baseChange L) => m • a))
    (A : AbelianVariety K) (R : A.points)
    (e : A.pointsOver L ≃+ (I → Point (W.baseChange L)))
    (he : ∀ g : L ≃ₐ[K] L, ∀ y : A.pointsOver L, ∀ i,
      e (g • y) i = Point.map (W' := W) g.toAlgHom (e y i))
    (hR : ∀ i, e (A.extend L R) i = weierstrassBasePoint W L (P i))
    (hd : DenseRange (fun n : ℤ => pointSupport A.variety (n • R).toMul))
    (lower : ActionCDLower A R L) :
    letI : TopologicalSpace (Point (W.baseChange L)) := ⊥
    IsOpen ((adelicKummerMap W L P (markedDivisionTower W P div)
      (markedDivisionTower_start W P div) (markedDivisionTower_step W P div)).range :
      Set (adelicTate I (Point (W.baseChange L)))) := by
  obtain ⟨_, _, bound⟩ := finiteKummerBound_of_CD17 W P count A R e he hR hd
    (actionCDDivision A R L lower)
  exact adelicKummer_open_of_index W L P (markedDivisionTower W P div)
    (markedDivisionTower_start W P div) (markedDivisionTower_step W P div)
    (adelicKummer_index_of_finite W L P (markedDivisionTower W P div)
      (markedDivisionTower_start W P div) (markedDivisionTower_step W P div) div bound).1

#print axioms n7ActualSigmaTower
end Q484.Height
