import Q484.HeightFull.MarkedUnitSigmaHeight
import Q484.AddChange.LetterSum
namespace Q484.HeightFull
open Q484.Height Q484.Height.MarkedUnit Q484.HeightGrid Q484.Local Q484.AddChange
open scoped Classical
set_option maxHeartbeats 2400000
variable {K C : Type} [Field K] [NumberField K] [Algebra K ℂ] [AddCommGroup C]
    {g₂ g₃ : K}

theorem markedSigmaFamily {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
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
      ∀ i k, ∀ (P : D.Point (j (q i k))) (N m : ℕ), 0 < N → m ≤ N →
      N • P = m • (⟨j (Y₀ i k).base,Additive.ofMul (Units.map σ.toMonoidHom (Y₀ i k).value.toMul)⟩ :
        D.Point (j (q i k))) →
      P.base ≠ 0 → P.base ≠ j (q i k) → P.base ≠ -(j (q i k)) →
      ∀ hF : B → ℝ, (∀ a, hF (j a) = height a) → (∀ x, 0 ≤ hF x) →
        (∀ (n : ℕ) x, hF (n • x) = (n : ℝ)^2 * hF x) →
        (∀ x y, hF (x+y) + hF (x-y) = 2*hF x + 2*hF y) →
        (∀ x, affineHeight (fun _ : Unit => markedX x) ≤ 2*hF x + cost) →
      jointEnvelope (fun z => (P.value.toMul : F) = z ∨ (P.value.toMul : F)⁻¹ = z) bound := by
  choose b hb using fun (i : I) (k : J i) => markedSigmaHeight height cost E (q i k) A₀ hA
    (hq i k) (hr i k) (Y₀ i k) disc ι proj h exactness log law realize simple ode
  letI := Fintype.ofFinite (Σ i, J i)
  let f := fun p : Σ i, J i => max 0 (b p.1 p.2)
  have fp : ∀ p ∈ Finset.univ, 0 ≤ f p := fun _ _ => le_max_left _ _
  refine ⟨∑ p, f p, Finset.sum_nonneg fp, ?_⟩
  intro F _ _ _ _ σ j B D ι' log' comp comm law' realize' nz hp hy i k P N m hn hm eq h0 h1 h2
    hF base nonneg scale parallelogram comparison
  have bound : b i k ≤ ∑ p, f p :=
    (le_max_right 0 (b i k)).trans (Finset.single_le_sum (f := f) fp (Finset.mem_univ ⟨i,k⟩))
  exact (hb i k F D ι' log' comp comm law' realize' nz hp hy P N m hn hm eq h0 h1 h2 hF
    base nonneg scale parallelogram comparison).mono (fun _ hx => hx) bound

#print axioms markedSigmaFamily
end Q484.HeightFull
