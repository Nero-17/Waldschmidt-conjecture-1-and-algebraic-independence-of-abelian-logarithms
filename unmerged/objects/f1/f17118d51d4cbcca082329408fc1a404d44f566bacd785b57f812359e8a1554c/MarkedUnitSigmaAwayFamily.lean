import Q484.HeightFull.MarkedUnitSigmaAway
import Q484.AddChange.LetterSum
namespace Q484.HeightFull
open Q484.Height Q484.Height.MarkedUnit Q484.HeightGrid Q484.Local Q484.AddChange
open NumberField
open scoped Classical
set_option maxHeartbeats 2400000
variable {K C : Type} [Field K] [NumberField K] [Algebra K ℂ] [AddCommGroup C]
    {g₂ g₃ : K}

theorem markedSigmaAwayFamily {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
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
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap K ℂ g₂ / 2)
    :
    ∃ (win : ∀ i, J i → Fin 3 → (markedShort g₂ g₃).Point) (H : ℝ), 0 ≤ H ∧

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
      ∃ cost : FinitePlace F → ℝ, (∀ v, 0 ≤ cost v) ∧ (∀ s, coefficientCost s cost (fun _ => 0) ≤ H) ∧
      ∀ (v : FinitePlace F) i k (P : D.Point (j (q i k))) (N m : ℕ), 0 < N → m ≤ N →
      N • P = m • (⟨j (Y₀ i k).base,Additive.ofMul (Units.map σ.toMonoidHom (Y₀ i k).value.toMul)⟩ :
        D.Point (j (q i k))) →
      P.base ≠ 0 → P.base ≠ j (q i k) → P.base ≠ -(j (q i k)) →
      ∀ (M : ℕ), 0 < M → (∀ w ∈ slopeWindow (j (q i k)) (j ∘ win i k), P.base+w ≠ 0 → v (markedX (P.base+w)) ≤ ((v (M:F))⁻¹)^2 * ((v (N:F))⁻¹)^2) →
      Real.log (max 1 (max (v (P.value.toMul : F)) (v ((P.value.toMul : F)⁻¹)))) ≤ 66*cost v+14*Real.log ((v ((M*N:ℕ):F))⁻¹) := by
  choose win c hc using fun (i : I) (k : J i) => markedSigmaAway E (q i k) A₀ hA
    (hq i k) (hr i k) (Y₀ i k) disc ι proj h exactness log law realize simple ode
  letI := Fintype.ofFinite (Σ i, J i)
  let f := fun p : Σ i, J i => c p.1 p.2
  have fp : ∀ p ∈ Finset.univ, 0 ≤ f p := fun p _ => (hc p.1 p.2).2.2.2.1
  refine ⟨win,∑ p, f p, Finset.sum_nonneg fp, ?_⟩
  intro F _ _ _ _ σ j B D ι' log' comp comm law' realize' nz hp hy
  choose cost nn hcst run using fun p : Σ i, J i => (hc p.1 p.2).2.2.2.2 F D ι' log' comp comm law' realize' nz hp hy
  refine ⟨fun v => ∑ p, cost p v,fun v => Finset.sum_nonneg fun p _ => nn p v,?_,?_⟩
  · intro s
    apply le_trans _ (Finset.sum_le_sum (s := Finset.univ) fun p _ => hcst p s)
    simp only [coefficientCost,mul_zero,Finset.sum_const_zero,add_zero,Finset.sum_div]
    rw [Finset.sum_comm]
  intro v i k P N m hn hm eq h0 h1 h2 M hM extra
  have hh := run ⟨i,k⟩ v P N m hn hm eq h0 h1 h2 M hM extra
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun p => cost p v) (fun p _ => nn p v) (Finset.mem_univ (⟨i,k⟩ : Σ i, J i))) (by norm_num)) le_rfl)
#print axioms markedSigmaAwayFamily
end Q484.HeightFull


