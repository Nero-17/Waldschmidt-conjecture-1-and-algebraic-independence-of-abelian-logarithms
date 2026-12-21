import Q484.Crystal.LevelChart
import Q484.Crystal.TatePower

namespace Q484.Crystal

/-- The marked identification on the special fibre is forced by rigidity.
The two branches are elements of the parameter ring in characteristic p. -/
theorem deuring72_specialize_nonzero
    {k A K L E R S T U I H : Type*}
    [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [Field K] [Algebra k K]
    (x : A →ₐ[k] k) (z : A) (hn : z ≠ 0) (hz : x z = 0)
    (j : A) (i : A →ₐ[k] K) (hi : Function.Injective i)
    (torsion : k → Type*) [∀ b, Finite (torsion b)]
    (basis : ∀ b, {φ : A →ₐ[k] k // φ j = b} → torsion b × torsion b)
    (rigid : ∀ b, Function.Injective (basis b))
    [Field L] [AddCommGroup E] [Ring R] [Ring S] [Ring T]
    [Module R E] [FaithfulSMul R E] [AddGroup U]
    (π : Lˣ → E) (surj : Function.Surjective π)
    (power : ∀ a (n : ℤ), π (a ^ n) = n • π a)
    (tate : Transcendental k (i j) → ∀ r : R, ∃ n : ℤ, ∀ a, r • π a = π (a ^ n))
    (base : S →+* R) (faithful : Function.Injective base)
    (specialize : S →+* T) (α : T) (hα : ∀ n : ℤ, α ≠ n) (m : ℤ)
    (s parameter : U) (fixed : s = parameter → Nonempty I)
    (reduce : I → H) (marked : H → Prop) (preserve : ∀ f, marked (reduce f))
    (unique : ∀ a b, marked a → marked b → a = b)
    (h : H) (hh : marked h)
    (compose : I → S) (compose₀ : H → T)
    (compat : ∀ f, specialize (compose f) = compose₀ (reduce f))
    (beta : compose₀ h = α + (m : T)) :
    s - parameter ≠ 0 := by
  apply sub_ne_zero.mpr
  apply branches_of_power_lifts π surj power
    (tate (full_level_generic_j x z hn hz j i hi torsion basis rigid))
    base faithful specialize α hα m s parameter
  intro he
  obtain ⟨f⟩ := fixed he
  exact ⟨compose f, (compat f).trans
    ((congrArg compose₀ (unique _ _ (preserve f) hh)).trans beta)⟩

#print axioms deuring72_specialize_nonzero

end Q484.Crystal
