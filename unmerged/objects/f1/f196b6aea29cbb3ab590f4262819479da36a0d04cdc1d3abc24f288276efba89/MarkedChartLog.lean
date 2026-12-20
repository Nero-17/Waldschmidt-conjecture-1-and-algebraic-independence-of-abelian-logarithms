import Q484.HeightFull.MarkedArchClassical
import Q484.HeightFull.MarkedComplexEmbed
import Q484.HeightComplex.FrameChart
namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid WeierstrassCurve.Affine Q484.Height.MarkedProjection
open scoped Classical
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true
variable {L I : Type} [Field L] [Algebra L ℂ] {J : I → Type} {g₂ g₃ : L}
    {S X Y : ℂ → ℂ}
    (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point)
    (lg : (markedShort g₂ g₃).Point → ℂ)
    (law : ∀ a, proj (lg a) = markedMapPoint (algebraMap L ℂ) g₂ g₃ a)
    (M : ∀ i, J i → (markedShort g₂ g₃).Point)

include law in
theorem markedChartLog
    (affine : ∀ z, S z ≠ 0 → ∃ h, proj z = Point.some (X z) (Y z/2) h)
    (zeros : ∀ z, S z = 0 ↔ proj z = 0)
    (nx : ∀ i j, markedX (M i j) ≠ 0) (ny : ∀ i j, markedY (M i j) ≠ 0) :
    let q := marks (fun i j => lg (M i j))
    let y := marks (fun i j => markedY (M i j))
    ∀ i j, S (q i j) ≠ 0 ∧ X (q i j) ≠ 0 ∧ Y (q i j) ≠ 0 ∧
      algebraMap L ℂ (y i j) = Y (q i j) := by
  intro q y i j
  cases i with
  | inr a => exact Empty.elim j
  | inl i =>
    have hn : M i j ≠ 0 := fun h => nx i j (by rw [h]; rfl)
    have hz : S (lg (M i j)) ≠ 0 := by
      rwa [Ne,zeros,law,map_eq_zero_iff _ (markedMapPoint_injective _ _ _)]
    obtain ⟨h,ha⟩ := affine _ hz
    have ex := markedMapPoint_X (algebraMap L ℂ) (M i j)
    have ey := markedMapPoint_Y (algebraMap L ℂ) (M i j)
    rw [← law,ha] at ex ey
    change 2 * (Y _/2) = _ at ey
    rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℂ) ≠ 0)] at ey
    exact ⟨hz,fun h => (map_ne_zero (algebraMap L ℂ)).mpr (nx i j) (ex.symm.trans h),
      fun h => (map_ne_zero (algebraMap L ℂ)).mpr (ny i j) (ey.symm.trans h),ey.symm⟩

include law in
theorem markedChartEmbed (F : Type) [Field F] [DecidableEq F] [CharZero F] [Algebra L F] [Algebra F ℂ]
    [IsScalarTower L F ℂ] :
    let move := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let uni := move.symm.toAddMonoidHom.comp proj
    let lift := (markedTransport (vectorGridShort (L:=F) g₂ g₃)).symm.toAddMonoidHom.comp
      (markedMapPoint (algebraMap L F) g₂ g₃)
    ∀ i j, uni (lg (M i j)) = complexPointEmbedding (markedShort g₂ g₃) F (lift (M i j)) := by
  intro move uni lift i j
  apply move.injective
  change move (move.symm (proj _)) = _
  rw [move.apply_symm_apply,law]
  exact (markedComplexEmbed (F:=F) g₂ g₃ (M i j)).symm
#print axioms markedChartLog
#print axioms markedChartEmbed
end Q484.HeightFull
