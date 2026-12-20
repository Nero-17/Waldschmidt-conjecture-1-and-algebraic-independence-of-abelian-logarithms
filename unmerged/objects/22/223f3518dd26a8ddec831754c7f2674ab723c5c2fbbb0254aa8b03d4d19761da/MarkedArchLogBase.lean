import Q484.HeightFull.MarkedComplexEmbed
import Q484.HeightFull.MarkedArchSigma
namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
theorem markedArchLogBase (g₂ g₃ : L)
    {S aux X Y ζ : ℂ → ℂ} (disc : SlopeDisc S aux X Y ζ ⊤)
    (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point)
    (affine : ∀ z, S z ≠ 0 → ∃ h, proj z = Point.some (X z) (Y z/2) h)
    (zeros : ∀ z, S z = 0 ↔ proj z = 0)
    {Λ quasi : ℤ × ℤ →+ ℂ} (periods : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap L ℂ g₂ / 2)
    (surj : Function.Surjective proj) :
    ∃ lg : (markedShort g₂ g₃).Point → ℂ,
      (∀ a, proj (lg a) = markedMapPoint (algebraMap L ℂ) g₂ g₃ a) ∧
      Nonempty (MarkedArchSigmaData (algebraMap L ℂ) g₂
        (fun b : (markedShort g₂ g₃).Point => markedX b) (fun b => markedY b) S lg) := by
  let emb := markedMapPoint (algebraMap L ℂ) g₂ g₃
  choose lg law using fun a => surj (emb a)
  refine ⟨lg,law,?_⟩
  have val (a : (markedShort g₂ g₃).Point) (z : ℂ) (hz : proj z = emb a) (ha : a ≠ 0) :
      S z ≠ 0 ∧ algebraMap L ℂ (markedX a) = X z ∧ algebraMap L ℂ (markedY a) = Y z := by
    have hinj : Function.Injective emb := markedMapPoint_injective _ _ _
    have nz : S z ≠ 0 := by rwa [Ne,zeros,hz,map_eq_zero_iff _ hinj]
    obtain ⟨ht,ht'⟩ := affine z nz
    have ex : markedX (emb a) = algebraMap L ℂ (markedX a) := markedMapPoint_X _ _
    have ey : markedY (emb a) = algebraMap L ℂ (markedY a) := markedMapPoint_Y _ _
    rw [← hz,ht'] at ex ey
    change 2 * (Y z/2) = _ at ey
    rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℂ) ≠ 0)] at ey
    exact ⟨nz,ex.symm,ey.symm⟩
  exact ⟨{ C := (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point
           A := aux
           X := X
           Y := Y
           ζ := ζ
           disc := disc
           emb := emb
           proj := proj
           Λ := Λ
           quasi := quasi
           periods := periods
           exactness := exactness
           law := law
           nz := fun a z hz ha => (val a z hz ha).1
           hp := fun a z hz ha => (val a z hz ha).2.1
           hy := fun a z hz ha => (val a z hz ha).2.2
           ode := ode }⟩
#print axioms markedArchLogBase
end Q484.HeightFull
