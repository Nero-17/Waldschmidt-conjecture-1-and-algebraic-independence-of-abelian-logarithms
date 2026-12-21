import Mathlib

namespace Q484.Crystal
open MvPolynomial
variable {K L σ ι T : Type*} [Field K] [Field L] [Algebra K L]

theorem deuring72_project_poly (φ : L →ₗ[K] K) (P : MvPolynomial σ L) :
    ∃ p : MvPolynomial σ K, ∀ x : σ → K,
      eval x p = φ (eval (algebraMap K L ∘ x) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨C (φ c), fun x => by simp⟩
  | add a b ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨p+q, fun x => by rw [map_add, hp, hq, map_add, map_add]⟩
  | mul_X a i ha =>
    obtain ⟨p,hp⟩ := ha
    refine ⟨p * X i, fun x => ?_⟩
    simp only [map_mul, eval_X, hp, Function.comp_apply]
    rw [mul_comm, mul_comm _ (algebraMap K L (x i)), ← Algebra.smul_def,
      map_smul, smul_eq_mul]

theorem deuring72_descend_values (x : T → σ → K) (y : T → ι → K)
    (P : ι → MvPolynomial σ L) (Q : MvPolynomial σ L)
    (t₀ : T) (nz : eval (algebraMap K L ∘ x t₀) Q ≠ 0)
    (values : ∀ t i, eval (algebraMap K L ∘ x t) (P i) =
      algebraMap K L (y t i) * eval (algebraMap K L ∘ x t) Q) :
    ∃ (p : ι → MvPolynomial σ K) (q : MvPolynomial σ K),
      eval (x t₀) q = 1 ∧ ∀ t i, eval (x t) (p i) = y t i * eval (x t) q := by
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one K nz
  obtain ⟨q,hq⟩ := deuring72_project_poly φ Q
  choose p hp using fun i => deuring72_project_poly φ (P i)
  refine ⟨p,q,(hq _).trans hφ,?_⟩
  intro t i
  rw [hp, hq, values, ← Algebra.smul_def, map_smul, smul_eq_mul]

end Q484.Crystal
