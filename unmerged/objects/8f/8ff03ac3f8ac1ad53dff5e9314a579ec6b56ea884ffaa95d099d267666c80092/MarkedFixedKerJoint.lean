import Q484.HeightFull.MarkedUnitOrbitNatural
import Q484.HeightFull.MarkedArchUni
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height Q484.HeightGrid WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1700000
variable {L F : Type} [Field L] [Field F] [CharZero F]
    [Algebra L F] [Algebra L ℂ] [Algebra F ℂ] [IsScalarTower L F ℂ]
    {B : Over (Spec (.of L))} [GrpObj B] [IsCommMonObj B]

theorem markedFixedKerJoint (g₂ g₃ : L)
    (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point)
    (log : (markedShort g₂ g₃).Point → ℂ)
    (law : ∀ a, proj (log a) = markedMapPoint (algebraMap L ℂ) g₂ g₃ a)
    (φ₀ : schemePoints B (Over.mk (𝟙 (Spec (.of L)))) →+ (markedShort g₂ g₃).Point)
    (inj₀ : Function.Injective φ₀)
    (aff : schemePoints B (Over.mk (fieldSpecMap L F)) →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (hx : ∀ a, markedX (aff (restrictPoints B (fieldPointArrow L F) a)) = algebraMap L F (markedX (φ₀ a)))
    (hy : ∀ a, markedY (aff (restrictPoints B (fieldPointArrow L F) a)) = algebraMap L F (markedY (φ₀ a)))
    (log' : Point ((markedShort g₂ g₃).baseChange F) → ℂ)
    (lawF : ∀ a, ((markedTransport (markedComplexCurve (F:=F) g₂ g₃)).symm.toAddMonoidHom.comp proj)
      (log' a) = complexPointEmbedding (markedShort g₂ g₃) F a) :
    ∃ mapK : (markedShort g₂ g₃).Point →+ Point ((markedShort g₂ g₃).baseChange F),
      (∀ a, mapK (φ₀ a) = aff (restrictPoints B (fieldPointArrow L F) a)) ∧
    ∃ (embK : (markedShort g₂ g₃).Point →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point)
      (embF : Point ((markedShort g₂ g₃).baseChange F) →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point),
      (∀ a, embF (mapK a) = embK a) ∧
      (∀ a, proj (log a) = embK a) ∧ (∀ a, proj (log' a) = embF a) := by
  let eqv := markedTransport (vectorGridShort (L:=F) g₂ g₃)
  let move := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
  refine ⟨eqv.symm.toAddMonoidHom.comp (markedMapPoint (algebraMap L F) g₂ g₃),?_,
    markedMapPoint (algebraMap L ℂ) g₂ g₃,
    move.toAddMonoidHom.comp (complexPointEmbedding (markedShort g₂ g₃) F),
    markedComplexEmbed (F:=F) g₂ g₃,law,?_⟩
  · intro a
    apply eqv.symm_apply_eq.mpr
    symm
    exact markedOrbitMapNatural φ₀ (eqv.toAddMonoidHom.comp aff) inj₀ (eqv.injective.comp inj)
      (fun b => (markedTransport_x _ _).trans (hx b))
      (fun b => (markedTransport_y _ _).trans (hy b)) a
  · intro a
    exact move.symm_apply_eq.mp (lawF a)
#print axioms markedFixedKerJoint
end Q484.HeightFull
