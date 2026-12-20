import Q484.HeightFull.MarkedArchUni
import Q484.HeightFull.MarkedArchUniData
import Q484.HeightFull.MarkedArchSigmaExists

namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2200000

theorem markedArchUniRealize {L : Type} [Field L] [Algebra L ℂ] (g₂ g₃ : L)
    {S aux X Y ζ : ℂ → ℂ} (disc : SlopeDisc S aux X Y ζ ⊤)
    (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point)
    (affine : ∀ z, S z ≠ 0 → ∃ h, proj z = Point.some (X z) (Y z/2) h)
    (zeros : ∀ z, S z = 0 ↔ proj z = 0)
    {Λ quasi : ℤ × ℤ →+ ℂ} (periods : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap L ℂ g₂ / 2)
    (surj : Function.Surjective proj)
    (F : Type) [Field F] [CharZero F] [Algebra L F] [Algebra F ℂ] [IsScalarTower L F ℂ] :
    let move := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let uni := move.symm.toAddMonoidHom.comp proj
    ∃ (lg : ((markedShort g₂ g₃).baseChange F).Point → ℂ)
      (D : SigmaExtension ((markedShort g₂ g₃).baseChange F).Point F),
      (∀ a, uni (lg a) = complexPointEmbedding (markedShort g₂ g₃) F a) ∧
      ∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
        sigmaMultiply S (lg a) (lg b) (lg c) := by
  obtain ⟨_,_,_,_,lg,law⟩ := markedArchUni g₂ g₃ proj affine zeros exactness surj F
  obtain ⟨d⟩ := markedArchUniData g₂ g₃ disc proj affine zeros periods exactness ode F lg law
  obtain ⟨D,realize⟩ := markedArchSigmaExists d
  exact ⟨lg,D,law,realize⟩

#print axioms markedArchUniRealize
end Q484.HeightFull
