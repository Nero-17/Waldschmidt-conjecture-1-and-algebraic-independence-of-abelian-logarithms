import Q484.HeightComplex.MarkedArchAdditionFull
import Q484.HeightComplex.MarkedArchOneVariable
import Q484.HeightComplex.MarkedCauchyGlobal
import Q484.HeightComplex.MarkedContour
import Q484.HeightComplex.MarkedZetaRegular
import Q484.HeightComplex.MarkedZetaPrincipal
import Q484.HeightComplex.MarkedTaylorUniform
import Q484.HeightComplex.MarkedLaurentRecovery
import Q484.HeightComplex.MarkedRainerCircle
import Q484.HeightComplex.MarkedRainerCompact
import Q484.HeightComplex.MarkedDlmfZeta
import Q484.HeightComplex.MarkedSigmaAdd
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Filter Topology
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2000000
variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]

structure WindowFW (D : EllipticChart J) (P : FW.Periods) (Λ quasi : ℤ × ℤ →+ ℂ) (i : I) : Prop where
  fw : FW.OneVariable P (hpPoleMarks D i)
  hadd : FW.Addition P D i (hpPoleMarks D i)
  sigma : SigmaPeriods D.S Λ quasi
  period_eq : ∀ k, Λ k = FW.period P k
  zeros : ∀ z, D.S z = 0 → ∃ k, z = FW.period P k
  add : ∀ j z, D.S z ≠ 0 → (D.X z - D.X (D.q i j)) * (D.S z * D.S (D.q i j))^2 =
      -(D.S (z + D.q i j) * D.S (z - D.q i j))

namespace MarkedArchClassical
variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} [Algebra L ℂ] {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)

theorem chartWindowFW (D : EllipticChart J) (hS : D.S = data.S)
    (hx : D.X = data.X) (hX : data.X = FW.wp data.periods)
    (hY : D.Y = data.Y) (hz : D.ζ = data.ζ)
    (dlmf : DlmfZetaPrime) (compact : FW.RainerCompact data.periods) (i : I) :
    WindowFW D data.periods data.Λ data.quasi i := by
  have hd := classicalZetaDerivative_of_dlmf dlmf
  have hζ : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z := by
    rw [← hS,← hz,← hx]
    exact D.hζ
  have poles : FW.ZetaPoles data.periods :=
    ⟨FW.markedZetaRegular data.periods hd, FW.markedZetaQuasi data.periods hd,
      data.markedZetaPrincipal hd hζ (fun z _ => congrFun hX z)⟩
  have residue := FW.torusResidues_of_rainerTotal (FW.rainerTotal_of_compact compact)
  have expansion (S : Finset ℂ) (_ : 0 ∈ S) : FW.LaurentExpansion data.periods S :=
    FW.laurentExpansion_of_contour (FW.contourLaw_of_residues residue poles)
      (FW.laurentCircle_classical hd data.periods S)
  refine ⟨FW.markedArchOneVariable data.periods D expansion
      (fun S _ => FW.markedLaurentCauchy data.periods S) i,
    data.chartAddition D hS (hx.trans hX) (fun z _ => congrFun hX z) hY hd hζ i,
    by rw [hS]; exact data.h, data.eq, ?_, ?_⟩
  · intro z h
    rw [hS] at h
    obtain ⟨a,ha⟩ := (data.exactness z).mp ((data.hz z).mp h)
    exact ⟨a,ha.symm.trans (data.eq a)⟩
  · intro j
    rw [hS,hx]
    exact Q484.HeightComplex.markedSigmaAdd data.disc (by rw [← hS]; exact D.hq i j)

#print axioms chartWindowFW
end MarkedArchClassical
end Q484.HeightFull

