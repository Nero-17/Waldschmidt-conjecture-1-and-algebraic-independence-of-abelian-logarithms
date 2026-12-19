import Q484.HeightFull.MarkedComplexEmbed
import Q484.Crystal.AffineChart

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.HeightFull WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 1800000

theorem firstVeluBaseX {L F : Type} [Field L] [Field F] [CharZero F]
    [Algebra L F] [Algebra F ℂ] [Algebra L ℂ] [IsScalarTower L F ℂ]
    (g₂ g₃ : L) (S X Y : ℂ → ℂ)
    (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point)
    (coords : ∀ z, S z ≠ 0 → ∃ h, proj z = .some (X z) (Y z/2) h)
    (hz : ∀ z, S z = 0 ↔ proj z = 0)
    (x : Point ((markedShort g₂ g₃).baseChange F)) (z : ℂ) (hx : x ≠ 0)
    (matchPoint : markedTransport (markedComplexCurve (F:=F) g₂ g₃)
      (complexPointEmbedding (markedShort g₂ g₃) F x) = proj z) :
    algebraMap F ℂ (affineCoords _ x false) = X z := by
  have nz : S z ≠ 0 := by
    intro h
    have h₀ := matchPoint.trans ((hz z).mp h)
    rw [map_eq_zero_iff _ (markedTransport (markedComplexCurve (F:=F) g₂ g₃)).injective,
      map_eq_zero_iff _ (complexPointEmbedding_injective _ _)] at h₀
    exact hx h₀
  obtain ⟨h,hp⟩ := coords z nz
  have emb : markedX (complexPointEmbedding (markedShort g₂ g₃) F x) =
      algebraMap F ℂ (affineCoords _ x false) := by
    cases x with
    | zero => exact (map_zero _).symm
    | some x y h => rfl
  rw [← emb, ← markedTransport_x (markedComplexCurve (F:=F) g₂ g₃), matchPoint, hp]
  rfl

#print axioms firstVeluBaseX
end Q484.Crystal.NeroFirstCopy
