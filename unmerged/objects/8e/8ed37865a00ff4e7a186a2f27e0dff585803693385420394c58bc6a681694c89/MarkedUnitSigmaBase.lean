import Q484.HeightFull.MarkedUnitSigmaAnalytic
import Q484.HeightFull.MarkedUnitSlopeAll

namespace Q484.HeightFull
open Q484.Height Q484.Height.MarkedUnit Q484.HeightGrid
open scoped Classical
variable {F L C : Type} [Field F] [CharZero F] [Algebra F ℂ] [NormedField L] [AddCommGroup C]
    {g₂ g₃ : F}

theorem markedSigmaSlope
    (E : SigmaExtension (markedShort g₂ g₃).Point F)
    {S A X Y ζ : ℂ → ℂ} (d : SlopeDisc S A X Y ζ ⊤)
    (ι : (markedShort g₂ g₃).Point →+ C) (proj : ℂ →+ C)
    (nz : ∀ a z, proj z = ι a → a ≠ 0 → S z ≠ 0)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z)
    (log : (markedShort g₂ g₃).Point → ℂ) (law : ∀ a, proj (log a) = ι a)
    (realize : ∀ a b c, algebraMap F ℂ ((E.μ a b c).toMul : F) =
      sigmaMultiply S (log a) (log b) (log c))
    (q : (markedShort g₂ g₃).Point) (t : Fin 3 → (markedShort g₂ g₃).Point)
    (hq : q ≠ 0) (hr : markedY q ≠ 0)
    (hinj : Function.Injective t) (ha : ∀ i, t i ≠ 0) (he : ∀ i, t i ≠ q)
    (hp : ∀ a z, proj z = ι a → a ≠ 0 → algebraMap F ℂ (markedX a) = X z)
    (hy : ∀ a z, proj z = ι a → a ≠ 0 → algebraMap F ℂ (markedY a) = Y z)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap F ℂ g₂ / 2)
    (τ : F →+* L) (D R H : ℝ) (hD : 0 ≤ D) (hr' : ‖(τ (markedY q))⁻¹‖ ≤ Real.exp D)
    (place : (R = 100*Real.exp D ∧ H = Real.log (600^3*1200) + 7*D) ∨
      (IsUltrametricDist L ∧ R = Real.exp D ∧ H = 7*D)) :
    pairFactorBound (E.projection q) (E.kernelValue q) (E.zeroSection q)
      (fun _ => rfl) τ (fun z => τ (markedX z)) q t R H := by
  exact markedSigmaAnalytic E d ι proj nz h exactness log law realize q t hq hr hinj ha he hp
    (markedSlopeAll (algebraMap F ℂ) d simple ι proj nz hp hy ode) τ D R H hD hr' place

theorem markedSigmaBase {U : Type} [AddCommGroup U]
    (E : SigmaExtension (markedShort g₂ g₃).Point F)
    {S A X Y ζ : ℂ → ℂ} (d : SlopeDisc S A X Y ζ ⊤)
    (ι : (markedShort g₂ g₃).Point →+ C) (proj : ℂ →+ C)
    (nz : ∀ a z, proj z = ι a → a ≠ 0 → S z ≠ 0)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z)
    (log : (markedShort g₂ g₃).Point → ℂ) (law : ∀ a, proj (log a) = ι a)
    (realize : ∀ a b c, algebraMap F ℂ ((E.μ a b c).toMul : F) =
      sigmaMultiply S (log a) (log b) (log c))
    (j : U →+ (markedShort g₂ g₃).Point) (hj : Function.Injective j)
    (q : U) (t : Fin 3 → U) (hq : q ≠ 0) (hr : markedY (j q) ≠ 0)
    (hinj : Function.Injective t) (ha : ∀ i, t i ≠ 0) (he : ∀ i, t i ≠ q)
    (hp : ∀ a z, proj z = ι a → a ≠ 0 → algebraMap F ℂ (markedX a) = X z)
    (hy : ∀ a z, proj z = ι a → a ≠ 0 → algebraMap F ℂ (markedY a) = Y z)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap F ℂ g₂ / 2)
    : ∀ {K : Type} [NormedField K] (τ : F →+* K) (D R H : ℝ)  , 0 ≤ D → ‖(τ (markedY (j q)))⁻¹‖ ≤ Real.exp D →
    ((R = 100*Real.exp D ∧ H = Real.log (600^3*1200) + 7*D) ∨
      (IsUltrametricDist K ∧ R = Real.exp D ∧ H = 7*D)) →
    pairFactorBound (E.projection (j q)) (E.kernelValue (j q)) (E.zeroSection (j q))
      (fun _ => rfl) τ (fun z => τ (markedX z)) (j q) (j ∘ t) R H := by
  intro K inst τ D R H hD hr' place
  exact markedSigmaSlope E d ι proj nz h exactness log law realize (j q) (j ∘ t)
    ((map_ne_zero_iff j hj).mpr hq) hr (hj.comp hinj)
    (fun i => (map_ne_zero_iff j hj).mpr (ha i)) (fun i e => he i (hj e))
    hp hy simple ode τ D R H hD hr' place

#print axioms markedSigmaSlope
#print axioms markedSigmaBase
end Q484.HeightFull
