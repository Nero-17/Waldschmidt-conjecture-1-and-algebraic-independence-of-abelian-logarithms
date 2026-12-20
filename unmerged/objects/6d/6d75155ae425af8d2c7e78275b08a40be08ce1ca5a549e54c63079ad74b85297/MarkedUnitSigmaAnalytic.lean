import Q484.HeightFull.MarkedUnitSigmaReal
import Q484.HeightFull.MarkedUnitAnalyticLaw

namespace Q484.HeightFull
open Q484.Height Q484.Height.MarkedUnit Q484.HeightGrid
open scoped Classical
variable {F L C : Type} [Field F] [CharZero F] [Algebra F ℂ] [NormedField L] [AddCommGroup C]
    {g₂ g₃ : F}

theorem markedSigmaAnalytic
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
    (hm : ∀ a b, validPair {0} a b → ∀ r s, proj r = ι a → proj s = ι b →
      algebraMap F ℂ (markedM a b) = ζ (r+s) - ζ r - ζ s)
    (τ : F →+* L) (D R H : ℝ) (hD : 0 ≤ D) (hr' : ‖(τ (markedY q))⁻¹‖ ≤ Real.exp D)
    (place : (R = 100*Real.exp D ∧ H = Real.log (600^3*1200) + 7*D) ∨
      (IsUltrametricDist L ∧ R = Real.exp D ∧ H = 7*D)) :
    pairFactorBound (E.projection q) (E.kernelValue q) (E.zeroSection q)
      (fun _ => rfl) τ (fun z => τ (markedX z)) q t R H := by
  exact markedAnalyticLaw (E.projection q) (E.kernelValue q) (E.zeroSection q)
    (fun _ => rfl) (algebraMap F ℂ) d ι proj nz (fun a => ⟨log a,law a⟩)
    q t hq hr hinj ha he hp hm
    (fun a b _ _ _ _ _ _ => E.sigma_sectionReal ι proj h exactness log law realize q a b)
    τ D R H hD hr' place

#print axioms markedSigmaAnalytic
end Q484.HeightFull
