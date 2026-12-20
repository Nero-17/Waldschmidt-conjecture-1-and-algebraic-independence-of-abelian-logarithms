import Q484.MixedSlots.ThreeShiftGeometric
import Q484.Height.PoolCofinite
import Q484.Scales.Negligible
import Q484.Main.PrimeStability
import Q484.MixedSlots.ThreeShiftOpen
import Q484.MixedSlots.ThreeShiftFixed
import Q484.MixedSlots.ThreeShiftIntegral
import Q484.MixedSlots.ThreeShiftLattice

namespace Q484.MixedSlots
open Q484.Crystal Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
open Filter MvPolynomial
attribute [local instance] weierstrassAction primeFact
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  [Normal K L] {E₀ : WeierstrassCurve.Affine K} {E : Fin 3 → WeierstrassCurve.Affine K}

theorem threeShiftPool (d₀ : CurveBetti E₀ L) (d : ∀ a, CurveBetti (E a) L)
    (ho : IsOpen (Set.range d₀.tate))
    (q : ∀ a, Point (E₀.baseChange L) →+ Point ((E a).baseChange L))
    (q' : ∀ a, Point ((E a).baseChange L) →+ Point (E₀.baseChange L))
    (onto : ∀ a, Function.Surjective (q a))
    (left : ∀ a x, q' a (q a x) = ((![1,5,14] : Fin 3 → ℕ) a)^2 • x)
    (hq : ∀ a (γ : L ≃ₐ[K] L) x, q a (γ • x) = γ • q a x)
    (c : Fin 3 → ℂ) (B : Fin 3 → Mat2 ℤ)
    (hexp : ∀ a x z, complexPointEmbedding E₀ L x = d₀.exp z →
      complexPointEmbedding (E a) L (q a x) = (d a).exp (c a * z))
    (hΛ : ∀ a (x y : ℤ), c a * d₀.Λ (x,y) =
      (d a).Λ (B a 0 0*x + B a 0 1*y,B a 1 0*x + B a 1 1*y))
    (e : Fin 6 ≃ Fin 3 × Fin 2) (R : Fin 3 → Mat2 ℚ) (hr : ∀ a, (R a).det ≠ 0)
    (hB : ∀ a, (B a).map (Int.castRingHom ℚ) = (((![1,5,14] : Fin 3 → ℕ) a : ℕ) : ℚ) • R a)
    (den : ℕ) (D : Matrix (Fin 6) (Fin 6) (MvPolynomial (Fin 5) ℤ))
    (hD : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (D i j) =
      den • neroSquareT (fun a => threeShiftIn e a * R a)
        (fun a => (R a)⁻¹ * threeShiftOut e a) i j)
    {b size : ℕ} {j : ℕ → ℕ} (hb : 0 < b) (hj : ∀ᶠ r in atTop, j r < size)
    (P : ℕ → Finset ℕ) [∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (pool : ∀ᶠ r in atTop, P r ⊆ Q484.Main.primeWindowSet (Q484.Scales.window b r (j r)))
    (N : ℕ → ℕ) [∀ r, NeZero (N r)]
    (M : ℕ → Type) [∀ r, Field (M r)] [∀ r, Algebra K (M r)] [∀ r, Algebra (M r) L]
    [∀ r, IsScalarTower K (M r) L] [∀ r, Normal K (M r)]
    (fixed : ∀ r (g : L ≃ₐ[K] L), g.restrictNormal (M r) = 1 →
      ∀ x : killedBy (25*196*N r) (Point (E₀.baseChange L)), g • x.val = x.val) :
    ∃ U : ∀ r, (M r ≃ₐ[K] M r) →* (Matrix (Fin 6) (Fin 6) (ZMod (N r)))ˣ,
      (∀ r (g : L ≃ₐ[K] L), (U r (g.restrictNormal (M r))).val =
        (threeShiftColumn (fun i => (d i).finiteMatrix (N r) (NeZero.ne _) g)).submatrix e e) ∧
      ∀ᶠ r in atTop, ∀ l : ↥(P r), ∀ (hd : l.val ∣ N r) (u : Fin 5 → ℤ),
        ∃ (γ : M r ≃ₐ[K] M r) (A : Matrix (Fin 6) (Fin 6) (ZMod l.val)) (z : ZMod l.val),
          (D.map (eval u)).map (Int.castRingHom (ZMod l.val)) = z • A ∧
          ∀ k : ℕ, ∀ v, threeShiftRho (U r) hd k γ v = (Q484.General.tensorMatrix k A).mulVec v := by
  obtain ⟨good,hgood,build⟩ := threeShiftGeometric d₀ d ho q q' onto left hq c B hexp hΛ e R hr hB den D hD
  choose U spec hit using fun r => build (N r) (M r) (fixed r)
  refine ⟨U,spec,?_⟩
  have hw := Q484.Scales.window_top_stages hb hj
  have hg := pool_cofinite P _ hw (by
    filter_upwards [pool] with r hp
    exact fun _ hl => (Q484.Main.primeWindow_mem (hp hl)).1.le)
    (P := fun l => l ∈ good) hgood
  filter_upwards [hg] with r hr
  exact fun l hd u => hit r ⟨l.val, Fact.out⟩ (hr l) hd u

#print axioms threeShiftPool
end Q484.MixedSlots
