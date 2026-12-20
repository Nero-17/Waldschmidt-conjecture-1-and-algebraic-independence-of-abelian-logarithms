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

theorem threeShiftGeometric (d₀ : CurveBetti E₀ L) (d : ∀ a, CurveBetti (E a) L)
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
        (fun a => (R a)⁻¹ * threeShiftOut e a) i j) :
    ∃ good : Set Nat.Primes, good ∈ Filter.cofinite ∧
    ∀ (N : ℕ) [NeZero N] (M : Type) [Field M] [Algebra K M] [Algebra M L]
      [IsScalarTower K M L] [Normal K M],
      (∀ g : L ≃ₐ[K] L, g.restrictNormal M = 1 →
        ∀ x : killedBy (25*196*N) (Point (E₀.baseChange L)), g • x.val = x.val) →
      ∃ U : (M ≃ₐ[K] M) →* (Matrix (Fin 6) (Fin 6) (ZMod N))ˣ,
      (∀ g : L ≃ₐ[K] L, (U (g.restrictNormal M)).val =
        (threeShiftColumn (fun i => (d i).finiteMatrix N (NeZero.ne N) g)).submatrix e e) ∧
      ∀ p ∈ good, ∀ (hd : p.val ∣ N) (u : Fin 5 → ℤ),
        ∃ (γ : M ≃ₐ[K] M) (A : Matrix (Fin 6) (Fin 6) (ZMod p.val)) (b : ZMod p.val),
          (D.map (eval u)).map (Int.castRingHom (ZMod p.val)) = b • A ∧
          ∀ k : ℕ, ∀ v, threeShiftRho U hd k γ v = (Q484.General.tensorMatrix k A).mulVec v := by
  let m : Fin 3 → ℕ := ![1,5,14]
  have hm : ∀ i, 0 < m i := by intro i; fin_cases i <;> decide
  obtain ⟨b,hb⟩ := threeShiftActual d₀ d q hq m e R hr den D hD
  obtain ⟨t,ht⟩ := eventually_atTop.1 (threeShiftIntegral B m R hm hB)
  let good := {p : Nat.Primes | max b t < p.val ∧ ∀ u : Fin 5 → ℤ,
    ∃ γ, d₀.finiteMatrix p.val p.property.ne_zero γ = fiveShears (fun i => (u i : ZMod p.val))}
  have large : ((fun p : Nat.Primes => p.val) ⁻¹' Set.Iic (max b t)).Finite :=
    (Set.finite_Iic _).preimage Subtype.val_injective.injOn
  have hg : good ∈ Filter.cofinite := by
    change ∀ᶠ p : Nat.Primes in Filter.cofinite, p ∈ good
    filter_upwards [large.eventually_cofinite_notMem, threeShiftOpen d₀ ho] with p hp hop
    exact ⟨lt_of_not_ge hp, hop⟩
  refine ⟨good,hg,?_⟩
  intro N nz M _ _ _ _ _ fixed
  obtain ⟨U,hU,useU⟩ := hb N M (fun g h =>
    threeShiftFixedAll N q q' onto left g (fun a => hq a g) (fixed g h))
  refine ⟨U,hU,?_⟩
  intro p hp hd u
  have h₁ := (le_max_left b t).trans hp.1.le
  have h₂ := (le_max_right b t).trans hp.1.le
  refine useU p.val p.property.ne_zero hd h₁ (fun i => (ht p.val h₂ i).1) ?_ u (hp.2 u)
  intro a
  exact (three_betti_lattice d₀ (d a) (q a) (c a) (B a) (hexp a) (hΛ a)
    p.val p.property.ne_zero).trans (ht p.val h₂ a).2

#print axioms threeShiftGeometric
end Q484.MixedSlots
