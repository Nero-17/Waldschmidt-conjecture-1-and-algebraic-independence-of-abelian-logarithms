import Q484.HeightFull.MarkedUnitSigmaTor
import Q484.HeightFull.MarkedDeletion
namespace Q484.HeightFull
open Q484.Height Q484.Height.MarkedUnit Q484.HeightGrid Q484.Local Q484.AddChange
open scoped Classical
set_option maxHeartbeats 2400000
variable {K C : Type} [Field K] [NumberField K] [Algebra K ℂ] [AddCommGroup C]
    {g₂ g₃ : K}

open Q484.Height.MarkedProjection
theorem chainSigmaRow {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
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
      ∀ (U H : Type) [AddCommGroup U] [AddCommGroup H] (φ : H →+ B),
      Function.Injective φ →
      ∀ (r : ∀ i, J i → H) (lift : ∀ i k, U →+ D.Point (φ (r i k)))
        (tor : ∀ i, Labels J i → F) (pts : I → H)
        (p x : U) (N m : ℕ), 0 < N → m ≤ N → N • x = m • p →
      (∀ i k, φ (r i k) = j (q i k)) →
      (∀ i k, tor (.inl i) k = ((lift i k x).value.toMul : F)) →
      (∀ i k, (lift i k p).base = j (Y₀ i k).base) →
      (∀ i k, (lift i k p).value.toMul = Units.map σ.toMonoidHom (Y₀ i k).value.toMul) →
      (∀ i k, (lift i k x).base = φ (pts i)) →
      Good pts r →
      ∀ i k, jointEnvelope (fun z => tor (.inl i) k = z ∨ (tor (.inl i) k)⁻¹ = z) bound := by
  obtain ⟨b,hb,works⟩ := markedSigmaTor height cost E q A₀ hA hq hr Y₀ disc ι proj h
    exactness log law realize simple ode
  refine ⟨b,hb,?_⟩
  intro F _ _ _ _ σ j B D ι' log' comp comm law' realize' nz hp hy
    hF base nonneg scale parallelogram comparison U H _ _ φ inj r lift tor pts p x N m hn hm
    hx he ht hpbase hpvalue hbase good
  have eq (i : I) (k : J i) : N • lift i k x = m • (⟨j (Y₀ i k).base,
      Additive.ofMul (Units.map σ.toMonoidHom (Y₀ i k).value.toMul)⟩ : D.Point (φ (r i k))) := by
    rw [← map_nsmul,hx,map_nsmul]
    apply congrArg (fun a : D.Point (φ (r i k)) => m • a)
    exact SigmaExtension.Point.ext (hpbase i k) (Additive.toMul.injective (hpvalue i k))
  intro i k
  · apply works F D ι' log' comp comm law' realize' nz hp hy hF base nonneg scale parallelogram
      comparison (fun i k => φ (r i k)) (fun i k => lift i k x) (fun i k => tor (.inl i) k)
      N (fun _ _ => m) hn (fun _ _ => hm) he ht eq _ _ _ i k
    · intro a l
      rw [hbase,← map_zero φ]
      exact inj.ne (good a).1
    · intro a l
      rw [hbase]
      exact inj.ne ((good a).2 l).1
    · intro a l
      rw [hbase,← map_neg]
      exact inj.ne ((good a).2 l).2


#print axioms chainSigmaRow
end Q484.HeightFull
