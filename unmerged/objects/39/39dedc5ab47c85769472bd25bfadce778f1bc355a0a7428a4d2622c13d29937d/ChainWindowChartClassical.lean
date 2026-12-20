import Q484.SingleCrystal.ChainWindowFW
import Q484.HeightComplex.MarkedArchLegendre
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
  have h := data.chartWindowFW D hS hX wp hY hζ dlmf compact i
  exact ⟨data.chartOmega legendre derivZ hd (fun z _ => congrFun wp z) horient,
    h.fw,h.hadd,h.sigma,h.period_eq,h.add⟩
#print axioms windowChartClassical
end Q484.HeightFull.MarkedArchClassical
