import Q484.HeightFull.ActionPure

namespace Q484.Height
open Q484.JointCrystal WeierstrassCurve.Affine
attribute [local instance] primeFact weierstrassAction
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
  [Algebra L ℂ] [IsAlgClosed L] (W : WeierstrassCurve.Affine K)
  (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
  (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)

local notation "D" => actionPureBetti (L := L) W exp Λ hexp hinj exactness

theorem h23TateIndex
    (ρ : (L ≃ₐ[K] L) →* (∀ p : Nat.Primes, (Mat2 ℤ_[p.val])ˣ))
    (index : ρ.range.FiniteIndex)
    (comparison : ∀ (g : L ≃ₐ[K] L) (p : Nat.Primes) (n : ℕ),
      (PadicInt.toZModPow n).mapMatrix (ρ g p).val =
        pureBlock (p.val^n) ((D).basis _ (pow_ne_zero n p.property.ne_zero)) g 1) :
    (D).tate.range.FiniteIndex := by
  have eq : ρ = (D).tate :=
    actionPureUnique (L := L) W exp Λ hexp hinj exactness ρ comparison
  exact eq ▸ index

#print axioms h23TateIndex
end Q484.Height
