import Q484.SingleCrystal.ChainSampleArchTor
import Q484.HeightFull.MarkedArchTorPeriod
import Q484.HeightFull.MarkedArchTorBasis
import Q484.SingleCrystal.ChainSampleArchRatio
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Height.MarkedProjection
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

theorem curveSampleArchTorActual {J T : Type} [Fintype J] [AddCommGroup T]
    (π : ℂ →+ T) (M : Set ℂ) (hM : IsCompact M)
    (cover : ∀ t, ∃ z ∈ M, π z = t) (S : ℂ → ℂ) {Λ quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S Λ quasi) (hz : ∀ z, S z = 0 → π z = 0)
    (exactness : ∀ t, π t = 0 ↔ ∃ a, Λ a = t)
    (ω₁ ω₂ : ℂ) (period_eq : ∀ k, Λ k = k.1 * ω₁ + k.2 * ω₂)
    (span : ∀ z : ℂ, ∃ a b : ℝ, z = a * ω₁ + b * ω₂)
    (w z₀ c s : J → ℂ) (hw' : ∀ j, S (w j) ≠ 0)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {F Z A E : Type} [Field F] [AddCommGroup Z]
    [AddCommGroup A] [AddCommGroup E] (τ : F →+* ℂ)
    (D : SigmaExtension A F) (ι : A →+ T) (log : A → ℂ)
    (_law : ∀ a, π (log a) = ι a)
    (_realize : ∀ a b d, τ ((D.μ a b d).toMul : F) =
      sigmaMultiply S (log a) (log b) (log d))
    (φ : E →+ A) (R : J → Type) [∀ j, AddCommGroup (R j)]
    (pr : ∀ j, R j →+ E) (lift : ∀ j, Z →+ R j)
    (κ : ∀ j, (pr j).ker ≃+ Additive Fˣ)
    (sec : ∀ j, E → R j) (hs : ∀ j x, pr j (sec j x) = x)
    (P : Z) (emb : E →+ T) (mark : J → E) (x : E)
    (a Y : J → F) (N m : ℕ) (v : Z), 0 < N → m ≤ N → N • v = m • P →
    (∀ j a b, κ j ⟨sec j a + sec j b - sec j (a+b), by
      change pr j _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) (φ (mark j))) →
    (∀ y, ι (φ y) = emb y) →
    (∀ j, emb (pr j (lift j P)) = π (z₀ j)) →
    (∀ j, τ (MarkedUnit.markedCoordinate (pr j) (κ j) (sec j) (hs j) (lift j P) : F) = c j) →
    (∀ j, τ (a j) = s j) →
    (∀ j, pr j (lift j v) = x) →
    (∀ j, emb (mark j) = π (w j)) →
    (∀ j, Y j = a j * (MarkedUnit.markedCoordinate (pr j) (κ j) (sec j) (hs j) (lift j v) : F)) →
    archAway π emb (ρ/N) x →
    (∀ j, archAway π emb (ρ/N) (x + mark j)) →
    ∀ j, ‖τ (Y j)‖ ≤ H*N ∧ ‖τ ((Y j)⁻¹)‖ ≤ H*N := by
  obtain ⟨g,hg⟩ := SigmaExtension.markedArchTorSpan Λ quasi ω₁ ω₂ period_eq span
  obtain ⟨H,hH,bound⟩ := curveSampleArchTor π M hM cover S h hz exactness g hg w z₀ c s hw' ρ hρ hρ'
  refine ⟨H,hH,?_⟩
  intro F Z A E _ _ _ _ τ D ι log law realize φ R _ pr lift κ sec hs P emb mark x a Y N m v
    hn hm hv hμ comm hz₀ hc ha hl he hY away plus
  let f : ∀ j, Z →+ D.Point (φ (mark j)) := fun j =>
    (D.sectionLift (φ (mark j)) (pr j) (κ j) (sec j) (hs j) φ (hμ j)).comp (lift j)
  exact bound τ D ι log law realize (fun j => φ (mark j)) f P emb mark x a Y N m v hn hm hv
    (fun j => (comm _).trans (he j)) (fun j => (comm _).trans (hz₀ j))
    hc ha (fun j => (comm _).trans (congrArg emb (hl j))) he hY away plus

#print axioms curveSampleArchTorActual
end Q484.JointCrystal
