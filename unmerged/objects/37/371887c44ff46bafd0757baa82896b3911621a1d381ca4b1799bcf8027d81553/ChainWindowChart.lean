import Q484.HeightComplex.MarkedCauchyGlobal
import Q484.HeightComplex.MarkedArchAdditionFull
import Q484.HeightComplex.MarkedArchOneVariable
import Q484.HeightComplex.MarkedEllipticChart
import Q484.HeightComplex.MarkedSigmaAdd
namespace Q484.HeightFull.MarkedArchClassical
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection Q484.Height
open scoped CategoryTheory.MonObj Classical
variable {L I : Type} [Field L] [NumberField L] [Algebra L ℂ] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)
    {J : I → Type} [∀ i, Fintype (J i)]

theorem windowChart (D : EllipticChart J) (hS : D.S = data.S)
    (hX : D.X = data.X) (hY : D.Y = data.Y) (hζ : D.ζ = data.ζ)
    (wp : data.X = FW.wp data.periods) (classicalDeriv : classicalZetaDerivative)
    (hex : ∀ S, 0 ∈ S → FW.LaurentExpansion data.periods S) (i : I) :
    FW.OneVariable data.periods (hpPoleMarks D i) ∧
    FW.Addition data.periods D i (hpPoleMarks D i) ∧
    SigmaPeriods D.S data.Λ data.quasi ∧
    (∀ k, data.Λ k = FW.period data.periods k) ∧
    ∀ j z, D.S z ≠ 0 → (D.X z - D.X (D.q i j)) * (D.S z * D.S (D.q i j))^2 =
      -(D.S (z + D.q i j) * D.S (z - D.q i j)) := by
  have hd := D.hζ
  rw [hζ,hS,hX] at hd
  refine ⟨FW.markedArchOneVariable data.periods D hex (fun S _ => FW.markedLaurentCauchy data.periods S) i,
    data.chartAddition D hS (hX.trans wp) (fun z _ => congrFun wp z) hY classicalDeriv hd i,
    hS.symm ▸ data.h,data.eq,?_⟩
  intro j z
  have hq := D.hq i j
  rw [hS] at hq
  rw [hX,hS]
  exact Q484.HeightComplex.markedSigmaAdd data.disc hq z

#print axioms windowChart
end Q484.HeightFull.MarkedArchClassical
