import JAASelected
import Mathlib.Algebra.MvPolynomial.Basic
namespace Q484.Main
open Finset MvPolynomial
open scoped Classical
variable {K I J σ : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype J]

noncomputable def jab_product_matrix (target : I ↪ (σ →₀ ℕ))
    (shift : J → σ →₀ ℕ) (gen : J → MvPolynomial σ K) : Matrix I J K :=
  Matrix.of fun i j => (monomial (shift j) (1 : K) * gen j).coeff (target i)

theorem jab_product_identity (target : I ↪ (σ →₀ ℕ))
    (shift : J → σ →₀ ℕ) (gen : J → MvPolynomial σ K) (a : I → J → K)
    (h : ∀ i, ∑ j, C (a i j) * (monomial (shift j) (1 : K) * gen j) =
      monomial (target i) (1 : K)) :
    jab_product_matrix target shift gen * (Matrix.of fun j i => a i j) = 1 := by
  ext r i
  have ht := congrArg (fun p : MvPolynomial σ K => p.coeff (target r)) (h i)
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [MvPolynomial.coeff_sum, coeff_C_mul, coeff_monomial] at ht
  by_cases hri : r = i
  · subst r
    simpa [jab_product_matrix, mul_comm] using ht
  · have hne : target r ≠ target i := target.injective.ne hri
    simpa [jab_product_matrix, hri, hne, Ne.symm hne, mul_comm] using ht

theorem jab_product_surjective (target : I ↪ (σ →₀ ℕ))
    (shift : J → σ →₀ ℕ) (gen : J → MvPolynomial σ K)
    (h : ∀ i, ∃ a : J → K, ∑ j, C (a j) * (monomial (shift j) (1 : K) * gen j) =
      monomial (target i) (1 : K)) :
    Function.Surjective (jab_product_matrix target shift gen).mulVec := by
  choose a ha using h
  intro y
  refine ⟨(Matrix.of fun j i => a i j).mulVec y, ?_⟩
  rw [Matrix.mulVec_mulVec, jab_product_identity target shift gen a ha, Matrix.one_mulVec]

theorem jab_product_selected (target : I ↪ (σ →₀ ℕ))
    (shift : J → σ →₀ ℕ) (gen : J → MvPolynomial σ K)
    (h : ∀ i, ∃ a : J → K, ∑ j, C (a j) * (monomial (shift j) (1 : K) * gen j) =
      monomial (target i) (1 : K)) :
    ∃ e : I ↪ J, ((jab_product_matrix target shift gen).submatrix id e).det ≠ 0 :=
  jaa_selected_det _ (jab_product_surjective target shift gen h)

theorem jab_product_height {W : Type} [Fintype W] (L g : ℕ)
    (target : I ↪ (σ →₀ ℕ)) (shift : J → σ →₀ ℕ)
    (gen : ↥((univ : Finset (Fin L)).powersetCard (g+1)) → J → MvPolynomial σ K)
    (h : ∀ t i, ∃ a : J → K, ∑ j, C (a j) * (monomial (shift j) (1 : K) * gen t j) =
      monomial (target i) (1 : K))
    (ab : W → K →*₀ ℝ) (weight : W → ℝ) (hw : ∀ w, 0 ≤ weight w)
    (B : ℝ) (hB : 0 ≤ B)
    (pf : ∀ d : K, d ≠ 0 → ∑ w, weight w * Real.log (ab w d) = 0)
    (each : ∀ t (e : I ↪ J), ((jab_product_matrix target shift (gen t)).submatrix id e).det ≠ 0 →
      (∑ w, weight w * max 0 (Real.log
        (ab w ((jab_product_matrix target shift (gen t)).submatrix id e).det))) ≤ B) :
    ∃ e : ↥((univ : Finset (Fin L)).powersetCard (g+1)) → (I ↪ J),
      (∀ t, ((jab_product_matrix target shift (gen t)).submatrix id (e t)).det ≠ 0) ∧
      (∑ w, weight w * max 0 (Real.log (ab w
        (∏ t, ((jab_product_matrix target shift (gen t)).submatrix id (e t)).det⁻¹)))) ≤
          (L.choose (g+1) : ℝ) * B ∧
      (L.choose (g+1) : ℝ) * B ≤ (L : ℝ)^(g+1) * B :=
  jaa_selected_height L g (fun t => jab_product_matrix target shift (gen t))
    (fun t => jab_product_surjective target shift (gen t) (h t)) ab weight hw B hB pf each
end Q484.Main
#print axioms Q484.Main.jab_product_selected
#print axioms Q484.Main.jab_product_height
