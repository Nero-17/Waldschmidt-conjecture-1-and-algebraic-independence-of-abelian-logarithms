import Q484.HeightComplex.RankFrameLogXY
import Q484.HeightComplex.RankFrameImage
import Q484.HeightFull.MarkedOrbitLocalS

namespace Q484.HeightFull
open Q484.Height
open scoped Classical
set_option maxHeartbeats 1200000

theorem rankStopSectionGeneratedCoeff (W : WeierstrassCurve.Affine ℤ) (hW : W.Δ ≠ 0)
    (L : Type) [Field L] [CharZero L] [Algebra L ℂ]
    {S X Y : ℂ → ℂ}
    (proj : ℂ →+ (markedShort (algebraMap L ℂ (algebraMap ℚ L ((W.c₄ : ℚ)/12)))
      (algebraMap L ℂ (algebraMap ℚ L ((W.c₆ : ℚ)/216)))).Point)
    (affine : ∀ z, S z ≠ 0 → ∃ h, proj z = .some (X z) (Y z/2) h)
    (zeros : ∀ z, S z = 0 ↔ proj z = 0)
    (P : (W.map (Int.castRingHom ℚ)).Point) (hp : P ≠ 0) (z : ℂ)
    (law : proj z = markedMapPoint (algebraMap L ℂ) _ _ (rankFrameImage W hW L P))
    (t ζ : ℂ) (ht : t - ζ = -(1 / (-2 * X z / Y z))) :
    algebraMap L ℂ (-(1 / (markedOrbitS (W.map (Int.castRingHom ℚ)) P : L))) = t - ζ := by
  have nz : S z ≠ 0 := by
    rw [ne_eq,zeros,law]
    exact (map_ne_zero_iff _ (markedMapPoint_injective _ _ _)).mpr
      ((map_ne_zero_iff _ (rankFrameImage_injective W hW L)).mpr hp)
  obtain ⟨hx,hy⟩ := rankFrameLogXY proj affine (rankFrameImage W hW L P) z nz law
  rw [ht,hx,hy,rankFrameImage_X W hW L P hp,rankFrameImage_Y W hW L P hp]
  have es : markedOrbitS (W.map (Int.castRingHom ℚ)) P =
      -2 * (bernardiX P + (W.b₂ : ℚ)/12) /
        (2 * bernardiY P + (W.a₁ : ℚ) * bernardiX P + W.a₃) := by
    rw [markedOrbitS,WeierstrassCurve.map_b₂]
    rfl
  rw [es, ← eq_ratCast (algebraMap ℚ L)]
  simp only [map_neg,map_div₀,map_one,map_mul,map_ofNat]
#print axioms rankStopSectionGeneratedCoeff
end Q484.HeightFull


