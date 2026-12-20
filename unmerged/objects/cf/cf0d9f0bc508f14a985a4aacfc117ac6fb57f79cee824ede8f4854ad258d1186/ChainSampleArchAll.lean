import Q484.SingleCrystal.ChainSampleArchVector
import Q484.SingleCrystal.ChainSampleArchTorActual
open Filter Topology Q484.Height.MarkedProjection
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Finset
open scoped Classical
set_option maxHeartbeats 4100000
set_option maxRecDepth 8192

theorem curveSampleArchAll {B T J G : Type} [AddCommGroup G] [AddCommGroup B] [AddCommGroup T] [Fintype J]
    (π : ℂ →+ T) (Λ quasi : ℤ × ℤ →+ ℂ) (onto : Function.Surjective π)
    (hinj : Function.Injective Λ) (exactness : ∀ w, π w = 0 ↔ ∃ a, Λ a = w)
    (ω₁ ω₂ : ℂ) (period_eq : ∀ k, Λ k = k.1 * ω₁ + k.2 * ω₂)
    (span : ∀ z : ℂ, ∃ a b : ℝ, z = a * ω₁ + b * ω₂)
    (P : FW.Periods) (eqP : ∀ k, Λ k = FW.period P k)
    (expV : ℂ × ℂ →+ G) (sectionV : T → G) (inc : ℂ →+ G) (ζ : ℂ → ℂ)
    (ch : ∀ a b, π a ≠ 0 → expV (a,b + ζ a) = sectionV (π a) + inc b)
    (vertical : ∀ a, expV (0,a) = 0 → a = 0)
    (periodV : ∀ k, expV (Λ k,quasi k) = 0)
    (proj : ∀ a b, expV (a,b) = 0 → π a = 0)
    (Z₀ W : ℂ) (reg : ∀ p, π p ≠ 0 → ContinuousAt ζ p)
    (pole : ∀ p, π p = 0 → ∃ g : ℂ → ℂ, ContinuousAt g p ∧
      ∀ᶠ z in 𝓝 p, z ≠ p → (z-p)*ζ z = g z)
    (K : Set ℂ) (hK : IsCompact K) (cover : ∀ t, ∃ z ∈ K, π z = t)
    (S U : ℂ → ℂ) (h : SigmaPeriods S Λ quasi) (hu : Continuous U)
    (hz : ∀ z, S z = 0 → π z = 0)
    (w z₀ c s : J → ℂ) (hw' : ∀ j, S (w j) ≠ 0)
    :
    ∃ C L H : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ 1 ≤ H ∧ ∀ {N : ℕ} [NeZero N]
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (emb : B →+ T) (_ : Function.Injective emb) (X : B → ℂ)
    (_ : ∀ b z, b ≠ 0 → π z = emb b → S z ≠ 0 → X b = U z / S z ^ 2)
    (D₀ : J → B) (x : B) (e : (Fin 2 → ZMod N) ≃ (ZMod N × ZMod N)),
    ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ Fintype.card (Option (Bool × J)) ∧
      ∀ a ∉ bad, let y := x + (β.symm (e a)).val
        ∀ {F Z A : Type} [Field F] [AddCommGroup Z]
    [AddCommGroup A] (τ : F →+* ℂ)
    (D : SigmaExtension A F) (ι : A →+ T) (log : A → ℂ)
    (_law : ∀ a, π (log a) = ι a)
    (_realize : ∀ a b d, τ ((D.μ a b d).toMul : F) =
      sigmaMultiply S (log a) (log b) (log d))
    (φ : B →+ A) (R : J → Type) [∀ j, AddCommGroup (R j)]
    (pr : ∀ j, R j →+ B) (lift : ∀ j, Z →+ R j)
    (κ : ∀ j, (pr j).ker ≃+ Additive Fˣ)
    (sec : ∀ j, B → R j) (hs : ∀ j x, pr j (sec j x) = x)
    (P₀ : Z) 
    (a Y : J → F) (m : ℕ) (v : Z), m ≤ N → N • v = m • P₀ →
    (∀ j a b, κ j ⟨sec j a + sec j b - sec j (a+b), by
      change pr j _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) (φ (D₀ j))) →
    (∀ y, ι (φ y) = emb y) →
    (∀ j, emb (pr j (lift j P₀)) = π (z₀ j)) →
    (∀ j, τ (MarkedUnit.markedCoordinate (pr j) (κ j) (sec j) (hs j) (lift j P₀) : F) = c j) →
    (∀ j, τ (a j) = s j) →
    (∀ j, pr j (lift j v) = y) →
    (∀ j, emb (D₀ j) = π (w j)) →
    (∀ j, Y j = a j * (MarkedUnit.markedCoordinate (pr j) (κ j) (sec j) (hs j) (lift j v) : F)) →
    ∀ (V : F) (r : ℕ), r ≤ N →
    N • (sectionV (emb y) + inc (τ V)) = r • expV (Z₀,W) →
    ‖τ V‖ ≤ L*N ∧ (∀ j, ‖τ (Y j)‖ ≤ H*N ∧ ‖τ ((Y j)⁻¹)‖ ≤ H*N) ∧
    y ≠ 0 ∧ ‖X y‖ ≤ C*N^2 ∧ ∀ j, y + D₀ j ≠ 0 ∧ y - D₀ j ≠ 0 ∧
      ‖X (y + D₀ j)‖ ≤ C*N^2 ∧ ‖X (y - D₀ j)‖ ≤ C*N^2 := by
  obtain ⟨ρ,C,L,hρ,hρ',hC,hL,grid⟩ := curveSampleArchVector (B:=B) (J:=J)
    π Λ quasi onto hinj exactness ω₁ ω₂ period_eq span P eqP expV sectionV inc ζ ch vertical
    periodV proj Z₀ W reg pole K hK cover S U h hu hz
  obtain ⟨H,hH,tor⟩ := curveSampleArchTorActual π K hK cover S h hz exactness ω₁ ω₂
    period_eq span w z₀ c s hw' ρ hρ hρ'
  refine ⟨C,L,H,hC,hL,hH,?_⟩
  intro N _ β emb hemb X eq D₀ x e
  obtain ⟨bad,hb,safe⟩ := grid β emb hemb X eq D₀ x e
  refine ⟨bad,hb,?_⟩
  intro digit hd y F Z A _ _ _ τ D ι log law realize φ R _ pr lift κ sec hs P₀ a Y m v hm hv
    hμ comm hz₀ hc ha hl he hY V r hr hV
  obtain ⟨vec,⟨away,plus⟩,hx⟩ := safe digit hd
  exact ⟨vec r hr _ hV,tor τ D ι log law realize φ R pr lift κ sec hs P₀ emb D₀ y a Y N m v
    (NeZero.pos N) hm hv hμ comm hz₀ hc ha hl he hY away (fun j => (plus j).1),hx⟩
#print axioms curveSampleArchAll
end Q484.JointCrystal

