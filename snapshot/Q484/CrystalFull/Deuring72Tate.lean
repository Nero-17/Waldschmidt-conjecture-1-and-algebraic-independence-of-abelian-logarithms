import Q484.Crystal.LevelChart
import Q484.Crystal.TatePower

namespace Q484.Crystal

/-- The chosen extension sends the generic invariant to a fixed pole.
Only endomorphisms coming from the generic fibre need power lifts. -/
theorem deuring72_scalar_at_pole
    {k R K L S : Type*} [Field k] [IsAlgClosed k]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [Field K] [Algebra k K] [Field L] [Algebra k L]
    [Ring S] (E : (K →ₐ[k] L) → Type*) [∀ f, AddCommGroup (E f)]
    [∀ f, Module S (E f)] [∀ f, FaithfulSMul S (E f)]
    (x : R →ₐ[k] k) (z : R) (hn : z ≠ 0) (hz : x z = 0)
    (j : R) (i : R →ₐ[k] K) (hi : Function.Injective i)
    (T : k → Type*) [∀ b, Finite (T b)]
    (basis : ∀ b, {φ : R →ₐ[k] k // φ j = b} → T b × T b)
    (rigid : ∀ b, Function.Injective (basis b))
    (v : L → ℝ) (t : L) (pole : 1 < v t)
    (extend : Transcendental k (i j) → ∃ f : K →ₐ[k] L, f (i j) = t)
    (uniformize : ∀ f : K →ₐ[k] L, 1 < v (f (i j)) →
      ∃ π : Lˣ → E f, Function.Surjective π ∧
        (∀ a (n : ℤ), π (a ^ n) = n • π a) ∧
        (∀ r : S, ∃ n : ℤ, ∀ a, r • π a = π (a ^ n)))
    (r : S) : ∃ n : ℤ, r = (n : S) := by
  obtain ⟨f, hf⟩ := extend (full_level_generic_j x z hn hz j i hi T basis rigid)
  obtain ⟨π, surj, power, lifts⟩ := uniformize f (by rw [hf]; exact pole)
  exact scalar_from_power_lifts π surj power lifts r

#print axioms deuring72_scalar_at_pole

end Q484.Crystal
