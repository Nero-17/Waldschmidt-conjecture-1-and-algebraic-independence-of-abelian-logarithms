import Q484.Main.ArithmeticTowers
import Q484.Main.JetControl
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical TensorProduct NumberField Fin.CommRing
open MvPolynomial Matrix Module Asymptotics Q484.Criterion
namespace Q484.Main
open Q484.Arch Q484.TangentBase Q484.Spread Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Q484.Upper

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}
    {n : ℕ} [Nonempty (Fin n)]
    {M : Type} [NontriviallyNormedField M] [CharZero M] [Algebra K M]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]

set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open Topology Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology

open Q484.PositiveSection Q484.Local Q484.Division
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

open Q484.MovingCompare Q484.Smooth Q484.FourierCut Q484.Tubes
open IsDedekindDomain
set_option maxHeartbeats 750000
theorem rebase_control (E : VectorExtension A)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (eₚ : (Fin n → M) → E.ambientPoints M)
    (Z : E.total.left.Opens) (J : Type) [Fintype J] (Y : J → Γ(E.total.left,Z))
    (H δ : ℝ) (x y : fieldSource K ⟶ E.total)
    (hx : pointSupport E.total x ∈ Z) (hy : pointSupport E.total y ∈ Z)
    (h : jetControl E params good eₚ (receivingRegular E Z Y hx) H δ) :
    jetControl E params good eₚ (receivingRegular E Z Y hy) H δ := by
  intro D hD L _ _ _ τ z hz σ hv
  have hh : SectionDirectionsL (E := E) (receivingRegular E Z Y hx) params good D := by
    refine ⟨hD.1, ?_⟩
    intro R _ _ t ht a i
    have eq : Q484.Mixed.translatedSectionChartL (E := E) (receivingRegular E Z Y hx) t ht a =
        Q484.Mixed.translatedSectionChartL (E := E) (receivingRegular E Z Y hy) t ht a := by
      unfold Q484.Mixed.translatedSectionChartL
      dsimp only [Q484.TangentBase.baseChart, pullChart, receivingRegular]
    rw [eq]
    exact hD.2 R t ht a i
  exact h D hh τ z hz σ hv

end Q484.Main

