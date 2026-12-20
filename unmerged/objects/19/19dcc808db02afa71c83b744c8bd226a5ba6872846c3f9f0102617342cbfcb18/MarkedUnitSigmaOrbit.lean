import Q484.HeightFull.MarkedUnitSigmaRow
import Q484.HeightFull.MarkedUnitOrbitMultiple
import Q484.HeightComplex.PoleTorValue
namespace Q484.HeightFull
open Q484.Height Q484.Height.MarkedUnit Q484.HeightGrid Q484.Local Q484.AddChange
open scoped Classical
set_option maxHeartbeats 2400000
variable {K C : Type} [Field K] [NumberField K] [Algebra K ℂ] [AddCommGroup C]
    {g₂ g₃ : K}

open Q484.Height.MarkedProjection
open Q484.Crystal
theorem markedSigmaOrbit {I : Type} [LinearOrder I] [Finite I] {J : I → Type} [∀ i, Finite (J i)]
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
      ∀ (r : ∀ i, J i → H) (T : ∀ i, J i → Type) [∀ i k, AddCommGroup (T i k)]
        (pr : ∀ i k, T i k →+ H) (κ : ∀ i k, (pr i k).ker ≃+ Additive Fˣ)
        (s : ∀ i k, H → T i k) (hs : ∀ i k a, pr i k (s i k a) = a)
        (lift : ∀ i k, U →+ T i k) (ψ : ∀ i k, T i k →+ D.Point (φ (r i k)))
        (basePt : U → I → H),
      (∀ i k z, pr i k (lift i k z) = basePt z i) →
      (∀ i k y, (ψ i k y).base = φ (pr i k y)) →
      (∀ i k a, ψ i k ((κ i k).symm a).val = ⟨0,a⟩) →
      (∀ i k c, c ≠ 0 → c ≠ r i k → c ≠ -r i k →
        ψ i k (s i k c) = D.zeroSection (φ (r i k)) (φ c)) →
      (∀ i k, φ (r i k) = j (q i k)) →
      ∀ (p x : U) (N n : ℕ) [NeZero N] (basis : killedBy N U ≃+ TorsionCoords I N)
        (β : killedBy N H ≃+ ZMod N × ZMod N) (f : Col I (PairIndex I) ≃ Fin n),
      N • x = p →
      (∀ i k, (ψ i k (lift i k p)).base = j (Y₀ i k).base) →
      (∀ i k, (ψ i k (lift i k p)).value.toMul = Units.map σ.toMonoidHom (Y₀ i k).value.toMul) →
      ∀ y : Multiplicative (Fin n → ZMod N),
      let row := hpOrbitInput x basis β f.symm y
      let tor := hpMarkedTor pr κ s hs (fun i k => lift i k) row.1 row.2.1 row.2.2
      Good (combined (basePt row.2.1) row.2.2) (marks r) →
      ∀ i k, jointEnvelope (fun z => tor i k = z ∨ (tor i k)⁻¹ = z) bound := by
  obtain ⟨b,hb,works⟩ := markedSigmaRow height cost E q A₀ hA hq hr Y₀ disc ι proj h
    exactness log law realize simple ode
  refine ⟨b,hb,?_⟩
  intro F _ _ _ _ σ j B D ι' log' comp comm law' realize' nz hp hy
    hF base nonneg scale parallelogram comparison U H _ _ φ inj r T instT pr κ s hs lift ψ basePt
    hl hproj hker hsec he p x N n _ basis β f div hpbase hpvalue y row tor good
  letI := instT
  have hx := markedUnitOrbitMultiple x basis β f p div (AddMonoidHom.id U) y
  refine works F D ι' log' comp comm law' realize' nz hp hy hF base nonneg scale parallelogram
    comparison U H φ inj r (fun i k => (ψ i k).comp (lift i k)) tor
    (combined (basePt row.2.1) row.2.2) p row.2.1 N (columnSplit I N (y.toAdd ∘ f)).1.1.val
    (NeZero.pos N) (ZMod.val_lt _).le hx he ?_ hpbase hpvalue ?_ good
  · intro i k
    change J i at k
    letI : AddCommGroup (T i k) := instT i k
    apply congrArg (fun a : Fˣ => (a : F))
    apply hpSigmaTorValue D φ (r i k) (pr i k) (κ i k) (s i k) (hs i k)
      (ψ i k) (hproj i k) (hker i k)
    rw [hl]
    have hg := ((combined_good _ _ _).mp good).1 i
    exact hsec i k _ hg.1 (hg.2 k).1 (hg.2 k).2
  · intro i k
    rw [AddMonoidHom.comp_apply,hproj,hl]
    rfl

#print axioms markedSigmaOrbit
end Q484.HeightFull


