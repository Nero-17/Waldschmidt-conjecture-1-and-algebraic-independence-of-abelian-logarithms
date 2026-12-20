import Q484.HeightFull.MarkedUnitAwayDivision
import Q484.HeightFull.MarkedUnitSigmaMap
import Q484.HeightFull.MarkedUnitSigmaBase
import Q484.HeightFull.MarkedUnitSigmaCompat

namespace Q484.HeightFull
open Q484.Height Q484.Height.MarkedUnit Q484.HeightGrid Q484.Local Q484.AddChange
open NumberField
open scoped Classical
set_option maxHeartbeats 2400000
variable {K C : Type} [Field K] [NumberField K] [Algebra K ℂ] [AddCommGroup C]
    {g₂ g₃ : K}

theorem markedSigmaAway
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
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap K ℂ g₂ / 2)
    :
    ∃ (t : Fin 3 → (markedShort g₂ g₃).Point) (H : ℝ), Function.Injective t ∧
      (∀ i, t i ≠ 0) ∧ (∀ i, t i ≠ q) ∧ 0 ≤ H ∧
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
      ∀ (v : FinitePlace F) (P : D.Point (j q)) (N m : ℕ), 0 < N → m ≤ N →
      N • P = m • (⟨j Y₀.base,Additive.ofMul (Units.map σ.toMonoidHom Y₀.value.toMul)⟩ :
        D.Point (j q)) →
      P.base ≠ 0 → P.base ≠ j q → P.base ≠ -(j q) →
      
      ∀ (M : ℕ), 0 < M → (∀ w ∈ slopeWindow (j q) (j ∘ t), P.base+w ≠ 0 → v (markedX (P.base+w)) ≤ ((v (M:F))⁻¹)^2 * ((v (N:F))⁻¹)^2) →
      Real.log (max 1 (max (v (P.value.toMul : F)) (v ((P.value.toMul : F)⁻¹)))) ≤ 66*cost v+14*Real.log ((v ((M*N:ℕ):F))⁻¹) := by
  obtain ⟨t,H,ht,ht₀,htq,hH,works⟩ := markedAwayDivision (E.projection q) (E.kernelValue q)
    (E.zeroSection q) (fun _ => rfl) Y₀ q A₀ hA
  refine ⟨t,H,ht,ht₀,htq,hH,?_⟩
  intro F _ _ _ _ σ j B D ι' log' comp comm law' realize' nz hp hy
  have compat := E.sigma_mu_compat D σ j ι ι' proj h exactness log log' law law' realize realize' comp comm
  have hr' : markedY (j q) ≠ 0 := by
    rw [show markedY (j q) = σ (markedY q) from markedMapPoint_Y σ q]
    exact (map_ne_zero σ).mpr hr
  have ode' : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap F ℂ (σ g₂) / 2 := by
    rw [comp]; exact ode
  obtain ⟨cost,hf,hc,run⟩ := works F (D.Point (j q)) (D.projection (j q)) (D.kernelValue (j q))
    (D.zeroSection (j q)) (fun _ => rfl) (E.sigmaPointMap D σ j compat q)
    (E.sigmaPointMap_kernel D σ j compat q) (E.sigmaPointMap_section D σ j compat q)
    (E.sigmaPointMap_proj D σ j compat q Y₀)
    (markedSigmaBase D disc ι' proj nz h exactness log' law' realize' j
      (markedMapPoint_injective σ g₂ g₃) q t hq hr' ht ht₀ htq hp hy simple ode')
  refine ⟨cost,hf,hc,?_⟩
  intro v P N m hn hm eq h0 h1 h2 M hM extra
  have bound := run v P N m hn hm eq h0 h1 h2 M hM extra
  rw [D.sigma_markedCoordinate] at bound
  exact bound

#print axioms markedSigmaAway
end Q484.HeightFull

