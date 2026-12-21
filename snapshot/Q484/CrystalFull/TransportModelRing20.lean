import Mathlib
namespace Q484.CrystalFull
open MvPolynomial
universe u v

theorem modelRing20 {R T : Type u} [CommRing R] {P : Type v} [CommRing P] [Algebra R P]
    (f : T → P) (al : ∀ r : R, ∃ t, f t = algebraMap R P r)
    (ad : ∀ x y, ∃ t, f t = f x + f y) (mu : ∀ x y, ∃ t, f t = f x * f y) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A) (j : A →ₐ[R] P),
      Function.Injective j ∧ ∀ z, (∃ a, j a = z) ↔ ∃ t, f t = z := by
  let φ : MvPolynomial T R →ₐ[R] P := aeval f
  let I := RingHom.ker φ.toRingHom
  let q := Ideal.Quotient.mkₐ R I
  let j := Ideal.Quotient.liftₐ I φ (fun _ h => h)
  have val (w : MvPolynomial T R) : j (q w) = φ w := rfl
  have rep (w : MvPolynomial T R) : ∃ t, f t = φ w := by
    induction w using MvPolynomial.induction_on with
    | C r => simpa only [φ, aeval_C] using al r
    | add p s hp hs =>
      obtain ⟨x, hx⟩ := hp
      obtain ⟨y, hy⟩ := hs
      rw [map_add, ← hx, ← hy]
      exact ad x y
    | mul_X p y hp =>
      obtain ⟨x, hx⟩ := hp
      rw [map_mul, ← hx, show φ (X y) = f y from aeval_X f y]
      exact mu x y
  refine ⟨MvPolynomial T R ⧸ I, inferInstance, inferInstance, j, ?_, ?_⟩
  · intro a b h
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective R I a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective R I b
    rw [val, val] at h
    apply Ideal.Quotient.eq.mpr
    change φ (x - y) = 0
    rw [map_sub, h, sub_self]
  · intro z
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mkₐ_surjective R I a
      exact rep w
    · rintro ⟨t, rfl⟩
      exact ⟨q (X t), (val _).trans (aeval_X f t)⟩

#print axioms modelRing20
end Q484.CrystalFull
