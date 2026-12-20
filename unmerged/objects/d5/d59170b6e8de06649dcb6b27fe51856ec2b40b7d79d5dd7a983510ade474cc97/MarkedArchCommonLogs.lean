import Q484.HeightFull.MarkedArchChange
import Q484.HeightFull.MarkedArchClassical
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddSection
open Q484.Projection.ProjectiveChart Q484.Height.MarkedProjectionData
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem markedArchCommonLogs {L I : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {A : AbelianVariety L} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total) (c g₂ : L)
    (data : MarkedArchClassical E e s c g₂) (R : I → E.points) :
    ∃ logZ logT : I → ℂ,
      (∀ i, restrictPoints E.total (fieldPointArrow L ℂ) (R i) = data.expV (logZ i,logT i)) ∧
      ∀ (F : Type) [Field F] [Algebra L F] (τ : F →ₐ[L] ℂ)
        (G : Over (Spec (.of L))) [GrpObj G] [IsCommMonObj G]
        (liftV : I → (G ⟶ E.total)) [∀ i, IsMonHom (liftV i)]
        (Rstar : schemePoints G (fieldSource L)),
        (∀ i, markedGroundMap (liftV i) Rstar = R i) → ∀ i,
        gridVectorHom E liftV (restrictPoints E.total (changeArrow τ)) i
          (restrictPoints G (fieldPointArrow L F) Rstar) = data.expV (logZ i,logT i) := by
  choose z hz using fun i => data.lift (restrictPoints E.total (fieldPointArrow L ℂ) (R i))
  refine ⟨fun i => (z i).1, fun i => (z i).2, fun i => (hz i).symm, ?_⟩
  intro F _ _ τ G _ _ liftV _ Rstar hR i
  exact (markedArchChange E liftV Rstar hR τ i).trans (hz i).symm
#print axioms markedArchCommonLogs
end Q484.HeightFull
