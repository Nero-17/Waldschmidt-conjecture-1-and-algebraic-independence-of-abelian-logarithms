import Q484.MixedSlots.ThreeShiftPrepared
import Q484.MixedSlots.ThreeShiftIntertwine

namespace Q484.MixedSlots
open Q484.Crystal Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
open Filter MvPolynomial
attribute [local instance] weierstrassAction
set_option maxHeartbeats 1600000

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  [Normal K L] {E₀ : WeierstrassCurve.Affine K} {E : Fin 3 → WeierstrassCurve.Affine K}

theorem threeShiftActual (d₀ : CurveBetti E₀ L) (d : ∀ a, CurveBetti (E a) L)
    (q : ∀ a, Point (E₀.baseChange L) →+ Point ((E a).baseChange L))
    (hq : ∀ a (γ : L ≃ₐ[K] L) x, q a (γ • x) = γ • q a x)
    (m : Fin 3 → ℕ) (e : Fin 6 ≃ Fin 3 × Fin 2)
    (R : Fin 3 → Mat2 ℚ) (hr : ∀ a, (R a).det ≠ 0)
    (den : ℕ) (D : Matrix (Fin 6) (Fin 6) (MvPolynomial (Fin 5) ℤ))
    (hD : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (D i j) =
      den • neroSquareT (fun a => threeShiftIn e a * R a)
        (fun a => (R a)⁻¹ * threeShiftOut e a) i j) :
    ∃ bound : ℕ, ∀ (N : ℕ) [NeZero N] (M : Type) [Field M] [Algebra K M] [Algebra M L]
      [IsScalarTower K M L] [Normal K M],
      (∀ g : L ≃ₐ[K] L, g.restrictNormal M = 1 →
        ∀ a, ∀ x : killedBy N (Point ((E a).baseChange L)), g • x.val = x.val) →
      ∃ U : (M ≃ₐ[K] M) →* (Matrix (Fin 6) (Fin 6) (ZMod N))ˣ,
      (∀ g : L ≃ₐ[K] L, (U (g.restrictNormal M)).val =
        (threeShiftColumn (fun i => (d i).finiteMatrix N (NeZero.ne N) g)).submatrix e e) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 0) (hd : ℓ ∣ N), bound ≤ ℓ →
        (∀ a, ¬ ℓ ∣ m a) →
        (∀ a, threeBettiMatrix d₀ (d a) ℓ hℓ (q a) = (m a : ZMod ℓ) •
          (R a).map (fun t => (t.num : ZMod ℓ) / (t.den : ZMod ℓ))) →
        ∀ u : Fin 5 → ℤ, (∃ γ, d₀.finiteMatrix ℓ hℓ γ = fiveShears (fun i => (u i : ZMod ℓ))) →
        ∃ (γ : M ≃ₐ[K] M) (B : Matrix (Fin 6) (Fin 6) (ZMod ℓ)) (c : ZMod ℓ),
          (D.map (eval u)).map (Int.castRingHom (ZMod ℓ)) = c • B ∧
          ∀ k : ℕ, ∀ v, threeShiftRho U hd k γ v = (Q484.General.tensorMatrix k B).mulVec v := by
  obtain ⟨bound,hbound⟩ := eventually_atTop.1 (threeShiftPrepared e R hr den D hD)
  refine ⟨bound, ?_⟩
  intro N nz M _ _ _ _ _ fixed
  obtain ⟨U,hU⟩ := threeShiftColumnRepresentation d N M fixed e
  refine ⟨U,hU,?_⟩
  intro ℓ inst hℓ hd le hm hR u lift
  obtain ⟨γ,hγ⟩ := lift
  apply threeShiftWitness U hd D u
  refine ⟨γ.restrictNormal M,den,?_⟩
  have act := hbound ℓ le u (fun a => (d a).finiteMatrix ℓ hℓ γ) (by
    intro a
    rw [← hγ]
    exact three_finite_intertwine d₀ (d a) ℓ hℓ (q a) (hq a) (m a) (hm a) _ (hR a) γ)
  exact act.trans (congrArg (fun B => (den : ZMod ℓ) • B)
    (threeShiftColumnReduce d N M e U hU hℓ hd γ).symm)

#print axioms threeShiftActual
end Q484.MixedSlots
