import Q484.SingleCrystal.ChainWindowChart
import Q484.HeightComplex.MarkedContour
import Q484.HeightComplex.MarkedZetaRegular
import Q484.HeightComplex.MarkedZetaPrincipal
import Q484.HeightComplex.MarkedTaylorUniform
import Q484.HeightComplex.MarkedLaurentRecovery
import Q484.HeightComplex.MarkedRainerCircle
import Q484.HeightComplex.MarkedRainerCompact
import Q484.HeightComplex.MarkedArchLegendre
import Q484.HeightComplex.MarkedDlmfZeta
namespace Q484.HeightFull.MarkedArchClassical
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection Q484.Height
open scoped CategoryTheory.MonObj Classical
variable {L I : Type} [Field L] [NumberField L] [Algebra L ℂ] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)
    {J : I → Type} [∀ i, Fintype (J i)]

theorem windowChartClassical (D : EllipticChart J) (hS : D.S = data.S)
    (hX : D.X = data.X) (hY : D.Y = data.Y) (hζ : D.ζ = data.ζ)
    (wp : data.X = FW.wp data.periods) (horient : 0 < (data.periods.a / data.periods.b).im)
    (legendre : classicalLegendreRelation) (dlmf : DlmfZetaPrime)
    (compact : FW.RainerCompact data.periods) (i : I) :
    (twistPeriods data.Λ data.quasi).det = twistTau ∧
    FW.OneVariable data.periods (hpPoleMarks D i) ∧
    FW.Addition data.periods D i (hpPoleMarks D i) ∧
    SigmaPeriods D.S data.Λ data.quasi ∧
    (∀ k, data.Λ k = FW.period data.periods k) ∧
    ∀ j z, D.S z ≠ 0 → (D.X z - D.X (D.q i j)) * (D.S z * D.S (D.q i j))^2 =
      -(D.S (z + D.q i j) * D.S (z - D.q i j)) := by
  have hd := D.hζ
  rw [hζ,hS,hX] at hd
  have derivZ := classicalZetaDerivative_of_dlmf dlmf
  have poles : FW.ZetaPoles data.periods :=
    ⟨FW.markedZetaRegular data.periods derivZ, FW.markedZetaQuasi data.periods derivZ,
      data.markedZetaPrincipal derivZ hd (fun z _ => congrFun wp z)⟩
  have residue := FW.torusResidues_of_rainerTotal (FW.rainerTotal_of_compact compact)
  have expansion (S : Finset ℂ) (_ : 0 ∈ S) : FW.LaurentExpansion data.periods S :=
    FW.laurentExpansion_of_contour (FW.contourLaw_of_residues residue poles)
      (FW.laurentCircle_classical derivZ data.periods S)
  exact ⟨data.chartOmega legendre derivZ hd (fun z _ => congrFun wp z) horient,
    data.windowChart D hS hX hY hζ wp derivZ expansion i⟩
#print axioms windowChartClassical
end Q484.HeightFull.MarkedArchClassical
