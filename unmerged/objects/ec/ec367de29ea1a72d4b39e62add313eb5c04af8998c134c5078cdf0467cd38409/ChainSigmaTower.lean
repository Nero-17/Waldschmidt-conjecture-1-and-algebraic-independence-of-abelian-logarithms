import Q484.SingleCrystal.ChainSigmaCanonical
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.HeightGrid
noncomputable section
set_option maxHeartbeats 1800000
variable {K F A B G : Type} [Field K] [Field F] [CharZero F] [Algebra K ℂ] [Algebra F ℂ]
  [Algebra K F] [IsScalarTower K F ℂ]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup G] {S U X Y ζ : ℂ → ℂ}
  {Λ quasi : ℤ × ℤ →+ ℂ}
theorem chainSigmaTower (h : SigmaPeriods S Λ quasi)
    (disc : SlopeDisc S U X Y ζ ⊤) (ι : A →+ G) (ι' : B →+ G) (j : A →+ B)
    (comm : ∀ a, ι' (j a) = ι a)
    (quotient : ℂ →+ G) (exactness : ∀ z, quotient z = 0 ↔ ∃ a, Λ a = z)
    (zeros : ∀ z, S z = 0 ↔ quotient z = 0)
    (log : A → ℂ) (law : ∀ a, quotient (log a) = ι a)
    (log' : B → ℂ) (law' : ∀ a, quotient (log' a) = ι' a)
    (E : SigmaExtension A K) (realize : ∀ a b c, algebraMap K ℂ ((E.μ a b c).toMul : K) =
      sigmaMultiply S (log a) (log b) (log c))
    (g₂ : K) (x y : B → F)
    (hx : ∀ a z, quotient z = ι' a → a ≠ 0 → algebraMap F ℂ (x a) = X z)
    (hy : ∀ a z, quotient z = ι' a → a ≠ 0 → algebraMap F ℂ (y a) = Y z)
    (ode : ∀ z, S z ≠ 0 → deriv Y z = 6 * X z ^ 2 - algebraMap K ℂ g₂ / 2) :
    ∃ D : SigmaExtension B F, (∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
      sigmaMultiply S (log' a) (log' b) (log' c)) ∧
      ∀ a b c, (D.μ (j a) (j b) (j c)).toMul =
        Units.map (algebraMap K F).toMonoidHom (E.μ a b c).toMul := by
  have eq (z : K) : algebraMap F ℂ (algebraMap K F z) = algebraMap K ℂ z :=
    (IsScalarTower.algebraMap_apply K F ℂ z).symm
  obtain ⟨D,hd⟩ := chainSigmaCanonical h disc ι' quotient exactness zeros log' law'
    (algebraMap K F g₂) x y hx hy (by intro z hz; rw [eq]; exact ode z hz)
  have comp (a : A) : quotient (log' (j a)) = quotient (log a) := by rw [law',comm,law]
  refine ⟨D,hd,?_⟩
  intro a b c
  apply Units.ext
  apply (algebraMap F ℂ).injective
  change algebraMap F ℂ ((D.μ (j a) (j b) (j c)).toMul : F) =
    algebraMap F ℂ (algebraMap K F ((E.μ a b c).toMul : K))
  rw [hd,eq,realize]
  exact h.mult_replace quotient exactness (comp a) (comp b) (comp c)

#print axioms chainSigmaTower
end
end Q484.JointCrystal
