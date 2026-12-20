import Q484.SingleCrystal.ChainTorusHeight
namespace Q484.HeightFull
open Q484.Height Q484.Height.MarkedUnit Q484.HeightGrid Q484.Local Q484.AddChange
open scoped Classical
set_option maxHeartbeats 2400000
variable {K C : Type} [Field K] [NumberField K] [Algebra K ℂ] [AddCommGroup C]
    {g₂ g₃ : K}

open Q484.Height.MarkedProjection
open Q484.Crystal
theorem chainTorusActual {I : Type} [LinearOrder I] [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    (height : (markedShort g₂ g₃).Point → ℝ) (cost : ℝ)
    (E : SigmaExtension (markedShort g₂ g₃).Point K)
    (q : ∀ i, J i → (markedShort g₂ g₃).Point) (A₀ : (markedShort g₂ g₃).Point) (hA : addOrderOf A₀ = 0)
    (hq : ∀ i k, q i k ≠ 0) (hr : ∀ i k, markedY (q i k) ≠ 0) (H₀ : Type) [AddCommGroup H₀] (φ₀ : H₀ →+ (markedShort g₂ g₃).Point)
    (T₀ : ∀ i, J i → Type) [∀ i k, AddCommGroup (T₀ i k)]
    (pr₀ : ∀ i k, T₀ i k →+ H₀) (κ₀ : ∀ i k, (pr₀ i k).ker ≃+ Additive Kˣ)
    (s₀ : ∀ i k, H₀ → T₀ i k) (hs₀ : ∀ i k a, pr₀ i k (s₀ i k a) = a)
    (x₀ : ∀ i k, T₀ i k)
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
        (lift : ∀ i k, U →+ T i k)
        (basePt : U → I → H),
      (∀ i k z, pr i k (lift i k z) = basePt z i) →
      (∀ i k a b, κ i k ⟨s i k a + s i k b - s i k (a+b), by
        change pr i k _ = 0
        rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) (φ (r i k))) →
      (∀ i k, φ (r i k) = j (q i k)) →
      ∀ (p : U) (N : ℕ) [NeZero N] (Hfix : Type),
      ∀ (e : H₀ →+ H) (t : ∀ i k, T₀ i k →+ T i k),
      (∀ a, φ (e a) = j (φ₀ a)) →
      (∀ i k, t i k (x₀ i k) = lift i k p) →
      (∀ i k a, e (pr₀ i k a) = pr i k (t i k a)) →
      (∀ i k u, t i k ((κ₀ i k).symm (Additive.ofMul u)).val =
        ((κ i k).symm (Additive.ofMul (Units.map σ.toMonoidHom u))).val) →
      (∀ i k, t i k (s₀ i k (pr₀ i k (x₀ i k))) = s i k (e (pr₀ i k (x₀ i k)))) →
      let tor := fun (m : ZMod N) (z : U) (_a : Fin 2 → Hfix) (b : Fin 2 → H) =>
        hpMarkedTor pr κ s hs (fun i k => lift i k) m z (fun _ => b)
      ∀ (m : ZMod N) z a b, N • z = m.val • p → Good (basePt z) r →
      ∀ i l, jointEnvelope (fun w => tor m z a b (.inl i) l = w ∨ (tor m z a b (.inl i) l)⁻¹ = w) bound := by
  obtain ⟨bound,hb,work⟩ := chainTorusHeight height cost E q A₀ hA hq hr H₀ φ₀ T₀ pr₀ κ₀ s₀ hs₀ x₀
    disc ι proj h exactness log law realize simple ode
  refine ⟨bound,hb,?_⟩
  intro F _ _ _ _ σ j B D ι' log' comp comm law' realize' nz hp hy
    hF base nonneg scale parallelogram comparison U H _ _ φ inj r T instT pr κ s hs lift basePt
    hl hμ he p N _ Hfix e t ec tx tp tk ts tor m z a b div good
  letI := instT
  exact work F D ι' log' comp comm law' realize' nz hp hy hF base nonneg scale parallelogram comparison
    U H φ inj r T pr κ s hs lift basePt hl hμ he p z N m.val (NeZero.pos N) m.val_lt.le div
    e t ec tx tp tk ts good

#print axioms chainTorusActual
end Q484.HeightFull
