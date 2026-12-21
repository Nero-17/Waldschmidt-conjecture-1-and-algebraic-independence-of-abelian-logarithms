import JEnd48Correction
import JEnd48UnitFirst
import JEnd48UnitSecond
import JEnd48Stable
import JEnd48Projection

namespace Q484.End48
open Module

theorem quintic_unit_images {R F U : Type*} [CommRing R] [Field F]
    [Module (ZMod 2) F] [AddCommGroup U] [Module (ZMod 2) U]
    (θ : R) (h4 : (4 : R) = 0) (hθ : θ ^ 5 = θ ^ 3 + 1)
    (red : R →+* F)
    (basis : LinearIndependent (ZMod 2) (fun i : Fin 5 => red θ ^ i.val))
    (δ : U →ₗ[ZMod 2] F) (a b : U)
    (ha : ∀ t, θ ^ 31 = 1 + 2 * t → δ a = red t)
    (hb : ∀ t, (θ - 1) ^ 31 = 1 + 2 * t → δ b = red t) :
    LinearIndependent (ZMod 2) ![a, b] := by
  apply LinearIndependent.of_comp δ
  have e : δ ∘ ![a, b] =
      ![red θ ^ 3 + red θ ^ 4, red θ ^ 2 + red θ ^ 3] := by
    funext i
    fin_cases i
    · change δ a = red θ ^ 3 + red θ ^ 4
      rw [ha _ (theta_pow_thirty_one_mod_four θ h4 hθ), map_add, map_pow, map_pow]
    · change δ b = red θ ^ 2 + red θ ^ 3
      rw [hb _ (quintic_second_unit_mod_four θ h4 hθ), map_add, map_pow, map_pow]
  rw [e]
  have hi := correctionIndependent (fun i : Fin 5 => red θ ^ i.val) basis
  change LinearIndependent (ZMod 2)
    (![red θ ^ 3 + red θ ^ 4, red θ ^ 2 + red θ ^ 3] : Fin 2 → F) at hi
  exact hi

theorem first_injective_of_descent_images {V U : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    [AddCommGroup U] [Module (ZMod 2) U]
    (T : V ≃ₗ[ZMod 2] V) (hT : T ^ 5 = 1)
    (ht : ∀ x, x + T x + T (T x) + T (T (T x)) + T (T (T (T x))) = 0)
    (p : V →ₗ[ZMod 2] U) (σ : U →ₗ[ZMod 2] U)
    (equivariant : ∀ x, p (T x) = σ (p x))
    (hd : finrank (ZMod 2) V = 4) (x y : V)
    (hi : LinearIndependent (ZMod 2) ![p x, p y]) :
    Function.Injective p := by
  refine local_first_injective T hT ht p ?_ hd (firstCoordinate_ne_zero p x y hi)
  intro z hz
  rw [equivariant, hz, map_zero]

#print axioms quintic_unit_images
#print axioms first_injective_of_descent_images
end Q484.End48
