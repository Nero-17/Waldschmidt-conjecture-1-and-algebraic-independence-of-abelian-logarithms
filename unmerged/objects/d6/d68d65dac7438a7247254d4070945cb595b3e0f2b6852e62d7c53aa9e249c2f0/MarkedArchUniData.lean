import Q484.HeightFull.MarkedComplexEmbed
import Q484.HeightFull.MarkedArchSigma
namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
theorem markedArchUniData (g₂ g₃ : L)
    {S aux X Y ζ : ℂ → ℂ} (disc : SlopeDisc S aux X Y ζ ⊤)
    (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point)
    (affine : ∀ z, S z ≠ 0 → ∃ h, proj z = Point.some (X z) (Y z/2) h)
    (zeros : ∀ z, S z = 0 ↔ proj z = 0)
    {Λ quasi : ℤ × ℤ →+ ℂ} (periods : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap L ℂ g₂ / 2)
    (F : Type) [Field F] [NumberField F] [Algebra L F] [Algebra F ℂ] [IsScalarTower L F ℂ] :
    let B := ((markedShort g₂ g₃).baseChange F).Point
    let move := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let uni := move.symm.toAddMonoidHom.comp proj
    ∀ (lg : B → ℂ), (∀ a, uni (lg a) = complexPointEmbedding (markedShort g₂ g₃) F a) →
      Nonempty (MarkedArchSigmaData (algebraMap F ℂ) (algebraMap L F g₂)
        (fun b : B => markedX b) (fun b => markedY b) S lg) := by
  intro B move uni log' law'
  let emb' := move.toAddMonoidHom.comp (complexPointEmbedding (markedShort g₂ g₃) F)
  have lawF (a) : proj (log' a) = emb' a := move.symm_apply_eq.mp (law' a)
  have valF (a : B) (z : ℂ) (hz : proj z = emb' a) (ha : a ≠ 0) :
      S z ≠ 0 ∧ algebraMap F ℂ (markedX a) = X z ∧ algebraMap F ℂ (markedY a) = Y z := by
    have hinj : Function.Injective emb' := move.injective.comp (complexPointEmbedding_injective _ _)
    have nz : S z ≠ 0 := by rwa [Ne,zeros,hz,map_eq_zero_iff _ hinj]
    obtain ⟨ht,ht'⟩ := affine z nz
    have ex : markedX (emb' a) = algebraMap F ℂ (markedX a) := by
      refine (markedTransport_x _ _).trans ?_
      cases a with
      | zero => exact (map_zero _).symm
      | some x y h => rfl
    have ey : markedY (emb' a) = algebraMap F ℂ (markedY a) := by
      refine (markedTransport_y _ _).trans ?_
      cases a with
      | zero => exact (map_zero _).symm
      | some x y h =>
        change 2 * algebraMap F ℂ y = algebraMap F ℂ (2*y)
        rw [map_mul,map_ofNat]
    rw [← hz,ht'] at ex ey
    change 2 * (Y z/2) = _ at ey
    rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℂ) ≠ 0)] at ey
    exact ⟨nz,ex.symm,ey.symm⟩
  refine ⟨{ C := (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point
            A := aux
            X := X
            Y := Y
            ζ := ζ
            disc := disc
            emb := emb'
            proj := proj
            Λ := Λ
            quasi := quasi
            periods := periods
            exactness := exactness
            law := lawF
            nz := fun a z hz ha => (valF a z hz ha).1
            hp := fun a z hz ha => (valF a z hz ha).2.1
            hy := fun a z hz ha => (valF a z hz ha).2.2
            ode := ?_ }⟩
  intro v hv
  rw [← IsScalarTower.algebraMap_apply L F ℂ g₂]
  exact ode v hv

#print axioms markedArchUniData
end Q484.HeightFull

