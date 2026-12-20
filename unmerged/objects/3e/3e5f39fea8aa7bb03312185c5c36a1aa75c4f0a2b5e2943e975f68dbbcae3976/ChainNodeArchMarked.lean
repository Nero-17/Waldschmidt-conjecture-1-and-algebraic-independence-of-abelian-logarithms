import Q484.SingleCrystal.ChainSampleArchAll
import Q484.SingleCrystal.ChainNodeArchVector
import Q484.SingleCrystal.ChainSampleArchScale
open Filter Topology Q484.Height.MarkedProjection
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Finset
open scoped Classical
set_option maxHeartbeats 4100000
set_option maxRecDepth 8192

def ArchRowPrice {B J R F : Type} [AddCommGroup B] [Field F] {N : ℕ}
    (τ : F →+* ℂ) (β : killedBy N B ≃+ ZMod N × ZMod N)
    (X : B → F) (D : J → B) (valid : R → Prop) (pt : R → B) (V : R → F) (Y : R → J → F)
    (C L H : ℝ) (y : B) : Prop :=
  ∀ u, valid u → pt u = y →
    ‖τ (V u)‖ ≤ L*N ∧ (∀ j, ‖τ (Y u j)‖ ≤ H*N ∧ ‖τ ((Y u j)⁻¹)‖ ≤ H*N) ∧
    y ≠ 0 ∧ ‖τ (X y)‖ ≤ C*N^2 ∧ ∀ j, y + D j ≠ 0 ∧ y - D j ≠ 0 ∧
      ‖τ (X (y + D j))‖ ≤ C*N^2 ∧ ‖τ (X (y - D j))‖ ≤ C*N^2

def ArchRowGrid {B J R F : Type} [AddCommGroup B] [Field F] {N : ℕ}
    (τ : F →+* ℂ) (β : killedBy N B ≃+ ZMod N × ZMod N)
    (X : B → F) (D : J → B) (valid : R → Prop) (pt : R → B) (V : R → F) (Y : R → J → F)
    (C L H : ℝ) (pole : ℕ) : Prop :=
  ∀ (x : B) (e : (Fin 2 → ZMod N) ≃ (ZMod N × ZMod N)),
    ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ pole ∧
      ∀ a ∉ bad, ArchRowPrice τ β X D valid pt V Y C L H (x + (β.symm (e a)).val)

theorem chainNodeArchMarked {T J G : Type} [AddCommGroup G] [AddCommGroup T] [Fintype J]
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
    ∃ C L H : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ 1 ≤ H ∧ ∀ {B : Type} [AddCommGroup B] {N : ℕ} [NeZero N]
    {F Z A R : Type} [Field F] [AddCommGroup Z] [AddCommGroup A]
    (τ : F →+* ℂ) (β : killedBy N B ≃+ ZMod N × ZMod N)
    (emb : B →+ T) (_ : Function.Injective emb) (X : B → F)
    (_ : ∀ b z, b ≠ 0 → π z = emb b → S z ≠ 0 → τ (X b) = U z / S z ^ 2)
    (mark : J → B) (valid : R → Prop) (pt : R → B) (V : R → F) (Y : R → J → F)
    (D : SigmaExtension A F) (ι : A →+ T) (log : A → ℂ)
    (_law : ∀ a, π (log a) = ι a)
    (_realize : ∀ a b d, τ ((D.μ a b d).toMul : F) =
      sigmaMultiply S (log a) (log b) (log d))
    (φ : B →+ A) (R' : J → Type) [∀ j, AddCommGroup (R' j)]
    (pr : ∀ j, R' j →+ B) (lift : ∀ j, Z →+ R' j)
    (κ : ∀ j, (pr j).ker ≃+ Additive Fˣ)
    (sec : ∀ j, B → R' j) (hs : ∀ j x, pr j (sec j x) = x)
    (P₀ : Z) (a : J → F) (m : R → ℕ) (v : R → Z),
    (∀ j a b, κ j ⟨sec j a + sec j b - sec j (a+b), by
      change pr j _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) (φ (mark j))) →
    (∀ y, ι (φ y) = emb y) →
    (∀ j, emb (pr j (lift j P₀)) = π (z₀ j)) →
    (∀ j, τ (MarkedUnit.markedCoordinate (pr j) (κ j) (sec j) (hs j) (lift j P₀) : F) = c j) →
    (∀ j, τ (a j) = s j) → (∀ j, emb (mark j) = π (w j)) →
    (∀ r, valid r → m r ≤ N ∧ N • v r = m r • P₀ ∧
      (∀ j, pr j (lift j (v r)) = pt r) ∧
      (∀ j, Y r j = a j * (MarkedUnit.markedCoordinate (pr j) (κ j) (sec j) (hs j) (lift j (v r)) : F)) ∧
      (pt r ≠ 0 → N • (sectionV (emb (pt r)) + inc (τ (V r))) = m r • expV (Z₀,W))) →
    ArchRowGrid τ β X mark valid pt V Y C L H (Fintype.card (Option (Bool × J))) := by
  obtain ⟨ρ,C,L,hρ,hρ',hC,hL,grid⟩ := chainNodeArchVector (J:=J)
    π Λ quasi onto hinj exactness ω₁ ω₂ period_eq span P eqP expV sectionV inc ζ ch vertical
    periodV proj Z₀ W reg pole K hK cover S U h hu hz
  obtain ⟨H,hH,tor⟩ := curveSampleArchTorActual π K hK cover S h hz exactness ω₁ ω₂
    period_eq span w z₀ c s hw' ρ hρ hρ'
  refine ⟨C,L,H,hC,hL,hH,?_⟩
  intro B _ N _ F Z A R _ _ _ τ β emb hemb X eq mark valid pt V Y D ι log law realize φ R' _
    pr lift κ sec hs P₀ a m v hμ comm hz₀ hc ha he row x e
  obtain ⟨bad,hb,safe⟩ := grid β emb hemb (fun b => τ (X b)) eq mark x e
  refine ⟨bad,hb,?_⟩
  intro digit hd r hr hpt
  obtain ⟨vec,⟨away,plus⟩,hx⟩ := safe digit hd
  obtain ⟨hm,hv,hl,hY,hV⟩ := row r hr
  rw [hpt] at hl hV
  exact ⟨vec _ hm _ (hV hx.1),tor τ D ι log law realize φ R' pr lift κ sec hs P₀ emb mark _ a (Y r)
    N (m r) (v r) (NeZero.pos N) hm hv hμ comm hz₀ hc ha hl he hY away (fun j => (plus j).1),hx⟩
#print axioms chainNodeArchMarked
end Q484.JointCrystal

