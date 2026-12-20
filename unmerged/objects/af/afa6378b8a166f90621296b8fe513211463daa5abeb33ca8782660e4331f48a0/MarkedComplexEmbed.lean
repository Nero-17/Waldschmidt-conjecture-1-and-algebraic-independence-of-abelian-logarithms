import Q484.HeightFull.MarkedTransport
import Q484.HeightFull.MarkedUnitMapUnique
import Q484.HeightFull.VectorGridX
import Q484.HeightFull.GridAffineValue

namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid WeierstrassCurve.Affine
open scoped Classical
variable {L F : Type} [Field L] [Field F] [CharZero F]
    [Algebra L F] [Algebra F ℂ] [Algebra L ℂ] [IsScalarTower L F ℂ]
    (g₂ g₃ : L)

theorem markedComplexCurve :
    (((markedShort g₂ g₃).baseChange F).baseChange ℂ).toAffine =
      markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃) := by
  rw [vectorGridShort,vectorGridShort,← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]

theorem markedComplexEmbed [DecidableEq F] :
    let eqv := markedTransport (vectorGridShort (L:=F) g₂ g₃)
    let j := markedMapPoint (algebraMap L F) g₂ g₃
    let emb := markedMapPoint (algebraMap L ℂ) g₂ g₃
    let move := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let emb' := move.toAddMonoidHom.comp (complexPointEmbedding (markedShort g₂ g₃) F)
    ∀ a, emb' (eqv.symm (j a)) = emb a := by
  intro eqv j emb move emb' a
  have hx (b) : markedX (emb' b) = algebraMap F ℂ (markedX b) := by
    refine (markedTransport_x _ _).trans ?_
    cases b with
    | zero => exact (map_zero _).symm
    | some x y h => rfl
  have hy (b) : markedY (emb' b) = algebraMap F ℂ (markedY b) := by
    refine (markedTransport_y _ _).trans ?_
    cases b with
    | zero => exact (map_zero _).symm
    | some x y h =>
      change 2 * algebraMap F ℂ y = algebraMap F ℂ (2*y)
      rw [map_mul,map_ofNat]
  have tx := markedTransport_x (vectorGridShort (L:=F) g₂ g₃) (eqv.symm (j a))
  have ty := markedTransport_y (vectorGridShort (L:=F) g₂ g₃) (eqv.symm (j a))
  change markedX (eqv (eqv.symm (j a))) = _ at tx
  change markedY (eqv (eqv.symm (j a))) = _ at ty
  rw [eqv.apply_symm_apply] at tx ty
  apply markedPoint_unique two_ne_zero
  · have hi : Function.Injective emb' := move.injective.comp (complexPointEmbedding_injective _ _)
    rw [map_eq_zero_iff _ hi, map_eq_zero_iff _ eqv.symm.injective,
      map_eq_zero_iff _ (markedMapPoint_injective _ _ _),
      map_eq_zero_iff _ (markedMapPoint_injective _ _ _)]
  · rw [hx,← tx]
    exact (congrArg (algebraMap F ℂ) (markedMapPoint_X (algebraMap L F) a)).trans
      ((IsScalarTower.algebraMap_apply L F ℂ _).symm.trans (markedMapPoint_X (algebraMap L ℂ) a).symm)
  · rw [hy,← ty]
    exact (congrArg (algebraMap F ℂ) (markedMapPoint_Y (algebraMap L F) a)).trans
      ((IsScalarTower.algebraMap_apply L F ℂ _).symm.trans (markedMapPoint_Y (algebraMap L ℂ) a).symm)

#print axioms markedComplexCurve
#print axioms markedComplexEmbed
end Q484.HeightFull
