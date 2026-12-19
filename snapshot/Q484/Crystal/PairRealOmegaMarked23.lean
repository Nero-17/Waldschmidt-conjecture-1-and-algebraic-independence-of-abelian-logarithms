import Q484.Crystal.PairRealOmegaUnit23
import Q484.HeightComplex.MarkedDlmfZeta

namespace Q484.Crystal.NeroFirstCopy
open Q484.Tensor
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.HeightFull Q484.HeightFull.MarkedArchClassical
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1800000

theorem pairRealOmegaMarked23 {m : ℕ} {F : Type} [Field F] [NumberField F] [Algebra F ℂ]
    {base : Fin m ⊕ (Fin m × Fin 4) → AbelianVariety F} {extn : ∀ r, VectorExtension (base r)}
    {emb : ∀ r, (base r).variety.left ⟶ space (Fin 3) F} [∀ r, IsClosedImmersion (emb r)]
    {s : ∀ r i, standardObject (base r) (emb r) i ⟶ (extn r).total}
    {c g₂ : Fin m ⊕ (Fin m × Fin 4) → F}
    (data : ∀ r, MarkedArchClassical (extn r) (emb r) (s r) (c r) (g₂ r))
    {auxProp : Fin m ⊕ (Fin m × Fin 4) → Prop}
    (arch : ∀ r, 0 < ((data r).periods.a / (data r).periods.b).im ∧
      (data r).X = FW.wp (data r).periods ∧
      (∀ z, (data r).S z ≠ 0 → HasDerivAt (data r).ζ (-(data r).X z) z) ∧ auxProp r)
    (leg : classicalLegendreRelation) (der : DlmfZetaPrime)
    {J : Type} {k d : ℕ} (w : J → Fin k → Fin m × Fin 4)
    (first : Fin k) (e : Coord (Fin m) J ≃ Fin d) :
    (physical w first (fun l => (2 * Real.pi * Complex.I : ℂ) •
      (twistPeriods (data (.inr l)).Λ (data (.inr l)).quasi)⁻¹) e).det ≠ 0 := by
  apply pairRealPhysicalUnit23 w first e
    (fun l => twistPeriods (data (.inr l)).Λ (data (.inr l)).quasi)
  intro l
  exact pairRealOmegaUnit23 (data (.inr l)) leg (classicalZetaDerivative_of_dlmf der)
    (arch (.inr l)).1 (arch (.inr l)).2.1 (arch (.inr l)).2.2.1

#print axioms pairRealOmegaMarked23
end Q484.Crystal.NeroFirstCopy
