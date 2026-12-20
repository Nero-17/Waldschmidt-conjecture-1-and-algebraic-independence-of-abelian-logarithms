import Q484.HeightFull.MarkedUnitShiftEnvelope
import Q484.HeightFull.MarkedUnitSigmaUniform
namespace Q484.HeightFull
open Q484.Height Q484.Height.MarkedUnit Q484.HeightGrid Q484.Local Q484.AddChange
open scoped Classical
set_option maxHeartbeats 2400000
variable {K C : Type} [Field K] [NumberField K] [Algebra K ℂ] [AddCommGroup C]
    {g₂ g₃ : K}

theorem markedSigmaHeight
    (height : (markedShort g₂ g₃).Point → ℝ) (cost : ℝ)
    (E : SigmaExtension (markedShort g₂ g₃).Point K)
    (q A₀ : (markedShort g₂ g₃).Point) (hA : addOrderOf A₀ = 0)
    (hq : q ≠ 0) (hr : markedY q ≠ 0) (Y₀ : E.Point q)
    {S A X Y ζ : ℂ → ℂ} (disc : SlopeDisc S A X Y ζ ⊤)
    (ι : (markedShort g₂ g₃).Point →+ C) (proj : ℂ →+ C)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z)
    (log : (markedShort g₂ g₃).Point → ℂ) (law : ∀ a, proj (log a) = ι a)
    (realize : ∀ a b c, algebraMap K ℂ ((E.μ a b c).toMul : K) =
      sigmaMultiply S (log a) (log b) (log c))
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap K ℂ g₂ / 2) :
    ∃ bound : ℝ,

      ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [Algebra F ℂ],
      let σ := algebraMap K F
      let j := markedMapPoint σ g₂ g₃
      let B := (markedShort (σ g₂) (σ g₃)).Point
      ∀ (D : SigmaExtension B F) (ι' : B →+ C) (log' : B → ℂ),
      (∀ z, algebraMap F ℂ (σ z) = algebraMap K ℂ z) →
      (∀ a, ι' (j a) = ι a) → (∀ a, proj (log' a) = ι' a) →
      (∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
        sigmaMultiply S (log' a) (log' b) (log' c)) →
      (∀ a z, proj z = ι' a → a ≠ 0 → S z ≠ 0) →
      (∀ a z, proj z = ι' a → a ≠ 0 → algebraMap F ℂ (markedX a) = X z) →
      (∀ a z, proj z = ι' a → a ≠ 0 → algebraMap F ℂ (markedY a) = Y z) →
      ∀ (P : D.Point (j q)) (N m : ℕ), 0 < N → m ≤ N →
      N • P = m • (⟨j Y₀.base,Additive.ofMul (Units.map σ.toMonoidHom Y₀.value.toMul)⟩ :
        D.Point (j q)) →
      P.base ≠ 0 → P.base ≠ j q → P.base ≠ -(j q) →
      ∀ hF : B → ℝ, (∀ a, hF (j a) = height a) → (∀ x, 0 ≤ hF x) →
        (∀ (n : ℕ) x, hF (n • x) = (n : ℝ)^2 * hF x) →
        (∀ x y, hF (x+y) + hF (x-y) = 2*hF x + 2*hF y) →
        (∀ x, affineHeight (fun _ : Unit => markedX x) ≤ 2*hF x + cost) →
      jointEnvelope (fun z => (P.value.toMul : F) = z ∨ (P.value.toMul : F)⁻¹ = z) bound := by
  obtain ⟨t,H,_,_,_,_,works⟩ := markedSigmaUniform E q A₀ hA hq hr Y₀ disc ι proj h
    exactness log law realize simple ode
  let extra := (slopeWindow q t).card * (4*height Y₀.base + 4*(∑ w ∈ slopeWindow q t, height w)+cost)
  refine ⟨66*H+7*extra+9*Real.log (600^3*1200),?_⟩
  intro F _ _ _ _ σ j B D ι' log' comp comm law' realize' nz hp hy P N m hn hm eq h0 h1 h2
    hF base nonneg scale parallelogram comparison
  have projEq : N • P.base = m • j Y₀.base := by
    have he := congrArg (D.projection (j q)) eq
    rw [map_nsmul,map_nsmul] at he
    exact he
  exact works F D ι' log' comp comm law' realize' nz hp hy P N m hn hm eq h0 h1 h2 extra
    (markedShiftEnvelope j (markedMapPoint_injective σ g₂ g₃) q t P.base Y₀.base markedX
      height hF base nonneg scale parallelogram cost comparison hn hm projEq)

#print axioms markedSigmaHeight
end Q484.HeightFull
