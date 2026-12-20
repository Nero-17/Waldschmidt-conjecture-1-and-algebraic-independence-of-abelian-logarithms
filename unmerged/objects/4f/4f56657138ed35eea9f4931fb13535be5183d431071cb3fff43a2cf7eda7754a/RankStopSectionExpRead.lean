import Q484.HeightFull.RankArchTorusSectionRead
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
noncomputable section
variable {L F : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field F] [Algebra L F]
    {A : AbelianVariety L} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ : L) (data : MarkedArchClassical E e s c g₂)

variable (k : Fin E.degree) (σ : F →ₐ[L] ℂ)
include data in
theorem rankStopSectionExpRead (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    {I G : Type} [AddCommGroup G] (p : G →+ (I → E.ambientPoints F))
    (R : G) (z t : I → ℂ) (mult : ℕ)
    (proj : ∀ i, restrictPoints A.variety (changeArrow σ) (E.project _ (p R i)) = data.projC (z i))
    (nz : ∀ i, data.projC (z i) ≠ 0)
    (beta : ∀ i, σ (rankArchTorusSectionBeta E e s c k (p R i)) = t i - data.ζ (z i)) :
    ∀ i, restrictPoints E.total (changeArrow σ) (p (mult • R) i) =
      data.expV (mult • z i,mult • t i) := by
  intro i
  have hn : E.project _ (p R i) ≠ 0 := by
    intro eq
    apply nz i
    rw [← proj i,eq,map_zero]
  have eq : restrictPoints E.total (changeArrow σ) (p R i) =
      vectorLocalAtZero E e s (restrictPoints A.variety (changeArrow σ) (E.project _ (p R i))) +
      vectorPairMap E (algebraMap L ℂ) (fun _ => c) (σ (rankArchTorusSectionBeta E e s c k (p R i))) :=
    rankArchTorusSectionRead E e s c g₂ data k σ deg hc hs
      (AddMonoidHom.id _) (E.project _) (AddEquiv.refl _) (fun _ => rfl) (p R i) hn
  rw [proj i,beta i,← data.ch (z i) _ (nz i),sub_add_cancel] at eq
  rw [map_nsmul p,Pi.smul_apply,map_nsmul,eq,← map_nsmul]
  rfl
#print axioms rankStopSectionExpRead
end
end Q484.HeightFull
