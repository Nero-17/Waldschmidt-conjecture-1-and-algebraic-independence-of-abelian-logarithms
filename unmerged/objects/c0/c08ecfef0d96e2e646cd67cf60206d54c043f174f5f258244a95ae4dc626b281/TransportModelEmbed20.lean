import Mathlib

namespace Q484.CrystalFull
universe u v
theorem modelEmbed20 {R B A : Type u} [CommRing R] [CommRing B] [CommRing A]
    [Algebra R B] [Algebra R A] {P : Type v} [CommRing P] [Algebra R P]
    (j : A →ₐ[R] P) (hj : Function.Injective j) (l : B →ₐ[R] P)
    (h : ∀ b, ∃ x, j x = l b) :
    ∃ a : B →ₐ[R] A, ∀ b, j (a b) = l b := by
  let e := AlgEquiv.ofInjective j hj
  let f := l.codRestrict j.range h
  refine ⟨e.symm.toAlgHom.comp f, fun b => ?_⟩
  exact congrArg (fun z : j.range => (z : P)) (e.apply_symm_apply (f b))

#print axioms modelEmbed20
end Q484.CrystalFull
