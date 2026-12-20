import Q484.HeightFull.MarkedUnitSigmaFamily
import Q484.AddChange.LetterSum
namespace Q484.HeightFull
open Q484.Height Q484.Height.MarkedUnit Q484.HeightGrid Q484.Local Q484.AddChange
open scoped Classical
set_option maxHeartbeats 2400000
variable {K C : Type} [Field K] [NumberField K] [Algebra K ℂ] [AddCommGroup C]
    {g₂ g₃ : K}

theorem markedSigmaTor {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    (height : (markedShort g₂ g₃).Point → ℝ) (cost : ℝ)
    (E : SigmaExtension (markedShort g₂ g₃).Point K)
    (q : ∀ i, J i → (markedShort g₂ g₃).Point) (A₀ : (markedShort g₂ g₃).Point) (hA : addOrderOf A₀ = 0)
    (hq : ∀ i k, q i k ≠ 0) (hr : ∀ i k, markedY (q i k) ≠ 0) (Y₀ : ∀ i k, E.Point (q i k))
    {S A X Y ζ : ℂ → ℂ} (disc : SlopeDisc S A X Y ζ ⊤)
    (ι : (markedShort g₂ g₃).Point →+ C) (proj : ℂ →+ C)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z)
    (log : (markedShort g₂ g₃).Point → ℂ) (law : ∀ a, proj (log a) = ι a)
    (realize : ∀ a b c, algebraMap K ℂ ((E.μ a b c).toMul : K) =
      sigmaMultiply S (log a) (log b) (log c))
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap K ℂ g₂ / 2) :
    ∃ bound : ℝ, 0 ≤ bound ∧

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
      ∀ hF : B → ℝ, (∀ a, hF (j a) = height a) → (∀ x, 0 ≤ hF x) →
        (∀ (n : ℕ) x, hF (n • x) = (n : ℝ)^2 * hF x) →
        (∀ x y, hF (x+y) + hF (x-y) = 2*hF x + 2*hF y) →
        (∀ x, affineHeight (fun _ : Unit => markedX x) ≤ 2*hF x + cost) →
      ∀ (r : ∀ i, J i → B) (P : ∀ i k, D.Point (r i k)) (tor : ∀ i, J i → F)
        (N : ℕ) (m : ∀ i, J i → ℕ), 0 < N → (∀ i k, m i k ≤ N) →
      (∀ i k, r i k = j (q i k)) →
      (∀ i k, tor i k = ((P i k).value.toMul : F)) →
      (∀ i k, N • P i k = m i k • (⟨j (Y₀ i k).base,
        Additive.ofMul (Units.map σ.toMonoidHom (Y₀ i k).value.toMul)⟩ : D.Point (r i k))) →
      (∀ i k, (P i k).base ≠ 0) → (∀ i k, (P i k).base ≠ r i k) →
      (∀ i k, (P i k).base ≠ -(r i k)) →
      ∀ i k, jointEnvelope (fun z => tor i k = z ∨ (tor i k)⁻¹ = z) bound := by
  obtain ⟨b,hb,works⟩ := markedSigmaFamily height cost E q A₀ hA hq hr Y₀ disc ι proj h
    exactness log law realize simple ode
  refine ⟨b,hb,?_⟩
  intro F _ _ _ _ σ j B D ι' log' comp comm law' realize' nz hp hy
    hF base nonneg scale parallelogram comparison r P tor N m hn hm he ht eq h0 h1 h2
  have er : r = fun i k => j (q i k) := funext fun i => funext (he i)
  subst r
  intro i k
  rw [ht i k]
  exact works F D ι' log' comp comm law' realize' nz hp hy i k (P i k) N (m i k) hn
    (hm i k) (eq i k) (h0 i k) (h1 i k) (h2 i k) hF base nonneg scale parallelogram comparison

#print axioms markedSigmaTor
end Q484.HeightFull
