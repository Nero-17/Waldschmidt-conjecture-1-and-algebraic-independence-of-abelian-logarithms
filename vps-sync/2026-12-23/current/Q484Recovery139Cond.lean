import Mathlib
open MvPolynomial
namespace Q484.Height
noncomputable section
variable {K : Type} [Field K] [CharZero K]

def n17ZField (g₂ : K) : Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K) :=
  (X 1 : MvPolynomial (Fin 3) K) • pderiv 0 +
    (6 * X 0 ^ 2 - C (g₂ / 2) : MvPolynomial (Fin 3) K) • pderiv 1 +
    (X 0 : MvPolynomial (Fin 3) K) • pderiv 2

theorem n17ZField_generators (g₂ : K) :
    n17ZField g₂ (X 0) = X 1 ∧
    n17ZField g₂ (X 1) = 6 * X 0 ^ 2 - C (g₂ / 2) ∧
    n17ZField g₂ (X 2) = X 0 ∧
    ∀ P Q, n17ZField g₂ (P * Q) = P * n17ZField g₂ Q + Q * n17ZField g₂ P := by
  refine ⟨?_, ?_, ?_, fun P Q => (n17ZField g₂).leibniz P Q⟩ <;>
    simp [n17ZField, pderiv_X, Pi.single_apply, smul_eq_mul]

theorem n17ZField_iterate (g₂ : K) {A : Type} [CommRing A] [Algebra K A]
    (ev : MvPolynomial (Fin 3) K →ₐ[K] A) (dz : Derivation K A A)
    (hx : dz (ev (X 0)) = ev (X 1))
    (hy : dz (ev (X 1)) = ev (6 * X 0 ^ 2 - C (g₂ / 2)))
    (hb : dz (ev (X 2)) = ev (X 0)) :
    ∃ P : ℕ → MvPolynomial (Fin 3) K, P 0 = X 0 ∧
      (∀ n, P (n+1) = n17ZField g₂ (P n)) ∧
      ∀ h : ℕ, ev (P (h-2)) = dz^[h-2] (ev (X 0)) := by
  obtain ⟨h0,h1,h2,hm⟩ := n17ZField_generators g₂
  have gen (i : Fin 3) : dz (ev (X i)) = ev (n17ZField g₂ (X i)) := by
    fin_cases i
    · exact hx.trans (congrArg ev h0.symm)
    · exact hy.trans (congrArg ev h1.symm)
    · exact hb.trans (congrArg ev h2.symm)
  have chain (P : MvPolynomial (Fin 3) K) : dz (ev P) = ev (n17ZField g₂ P) := by
    induction P using MvPolynomial.induction_on with
    | C a =>
      change dz (ev (algebraMap K _ a)) = ev (n17ZField g₂ (algebraMap K _ a))
      rw [ev.commutes, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
    | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
    | mul_X P i hP =>
      rw [map_mul, Derivation.leibniz, hm, map_add, map_mul, map_mul, gen, hP]
      simp only [smul_eq_mul]
  refine ⟨fun n => (n17ZField g₂)^[n] (X 0), rfl, fun n => Function.iterate_succ_apply' _ n _, ?_⟩
  intro h
  generalize h - 2 = n
  change ev ((n17ZField g₂)^[n] (X 0)) = dz^[n] (ev (X 0))
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← chain, ih]
end
end Q484.Height
