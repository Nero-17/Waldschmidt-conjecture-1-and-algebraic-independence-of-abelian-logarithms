import Q484.HeightFull.PicIdealRegular
import Q484.HeightFull.MarkedUnitPivotNear
import Q484.HeightFull.MarkedArchClassical

namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {C : AbelianVariety K}
    {E : VectorExtension C}
    {e : C.variety.left ⟶ space (Fin 3) K} [IsClosedImmersion e]
    {s : ∀ i, standardObject C e i ⟶ E.total} {c g₂ : K}
    {W : WeierstrassCurve.Affine ℂ} [W.IsElliptic]

theorem picIdealArch (data : MarkedArchClassical E e s c g₂)
    (b : K) (u : C.pointsOver ℂ ≃+ W.Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (h₃ : W.a₃ = 0) (h₆ : W.a₆ = algebraMap K ℂ b) :
    (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b ∧
    ∀ V : C.variety.left.Opens, ∀ h : V ≤ actionPolarOpen e b,
      (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V →
      IsDomain Γ((vectorOpen C V).left, ⊤) ∧
      (vectorOpenLE C h).left.appTop (actionPolarParam e b) ≠ 0 := by
  refine ⟨actionPolarOrigin e b u rep data.projC, ?_⟩
  have chart := fun z (hz : data.S z ≠ 0) => data.chart z (mt (data.hz z).mpr hz)
  choose mem coords using chart
  obtain ⟨y,hy,hne⟩ := picIdealPoint e b u rep data.projC data.disc data.h.simple
    (markedPivotNear e data.h data.projC mem coords)
  intro V h hv
  exact picIdealRegular e b u rep h₃ h₆ y hy hne h ⟨⟨_,hv⟩⟩

#print axioms picIdealArch
end Q484.HeightFull
