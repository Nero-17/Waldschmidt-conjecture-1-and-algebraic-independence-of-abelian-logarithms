import Q484.HeightComplex.MarkedArchLegendre
import Q484.Crystal.ExceptionNeroFirstPhysicalScalar
import Q484.Crystal.ExceptionNeroFirstCMPeriod

namespace Q484.Crystal.NeroFirstCopy
open Q484.Tensor
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.HeightFull Q484.HeightFull.MarkedArchClassical
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra

theorem pairRealOmegaUnit23 {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {A : AbelianVariety L} {E : VectorExtension A}
    {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)
    (leg : classicalLegendreRelation) (der : classicalZetaDerivative)
    (orient : 0 < (data.periods.a / data.periods.b).im)
    (hx : data.X = FW.wp data.periods)
    (hz : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z) :
    let Ω := twistPeriods data.Λ data.quasi
    IsUnit Ω.det ∧ (twistTau • Ω⁻¹).det ≠ 0 := by
  intro Ω
  have hd : twistTau ≠ 0 := by
    change (2 * Real.pi * Complex.I : ℂ) ≠ 0
    exact mul_ne_zero
      (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have eq : Ω.det = twistTau :=
    data.chartOmega leg der hz (fun z _ => congrFun hx z) orient
  exact ⟨isUnit_iff_ne_zero.mpr (eq.trans_ne hd),
    (firstCMPeriod Ω 1 1 twistTau eq hd (by simp)).2.trans_ne hd⟩

theorem pairRealPhysicalUnit23 {I J : Type} {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    (Ω : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (hu : ∀ l, IsUnit (Ω l).det ∧ (twistTau • (Ω l)⁻¹).det ≠ 0) :
    (physical w first (fun l => twistTau • (Ω l)⁻¹) e).det ≠ 0 :=
  firstPhysicalDet w first e _ (fun l => (hu l).2)

#print axioms pairRealOmegaUnit23
#print axioms pairRealPhysicalUnit23
end Q484.Crystal.NeroFirstCopy
