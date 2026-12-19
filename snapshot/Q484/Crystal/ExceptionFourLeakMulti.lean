import Q484.Crystal.ExceptionFourLeakDegree

namespace Q484.Crystal
open MvPolynomial

variable {σ K ι ζ : Type*} [Field K]

theorem fourLeak_multi (s : Finset ι) (z : Finset ζ) (a b x y : ι → σ)
    (ha : ∀ i j, a j ≠ x i) (hb : ∀ i j, b j ≠ x i) (hy : ∀ i j, y j ≠ x i)
    (t j h : ι → ℕ) (P : MvPolynomial σ K)
    (c : ζ → MvPolynomial σ K) (F : ζ → ι → MvPolynomial σ K)
    (expansion : (∏ i ∈ s, X (x i) ^ h i) * P = ∑ w ∈ z, c w * ∏ i ∈ s, F w i)
    (branch : ∀ w ∈ z, ∀ i ∈ s,
      fourLeakForm a b x y i ^ (t i - min (t i) (j i + h i)) ∣ F w i) :
    ∃ Q : MvPolynomial σ K,
      P = (∏ i ∈ s, fourLeakForm a b x y i ^ (t i - min (t i) (j i + h i))) * Q := by
  apply fourLeak_global s a b x y ha hb hy (fun i => t i - min (t i) (j i + h i)) h P
  rw [expansion]
  apply Finset.dvd_sum
  intro w hw
  apply dvd_mul_of_dvd_right
  have aux : ∀ u : Finset ι, u ⊆ s →
      (∏ i ∈ u, fourLeakForm a b x y i ^ (t i - min (t i) (j i + h i))) ∣
        ∏ i ∈ u, F w i := by
    classical
    intro u
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i u hi ih =>
      intro hsub
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact mul_dvd_mul (branch w hw i (hsub (Finset.mem_insert_self _ _)))
        (ih (fun _ hu => hsub (Finset.mem_insert_of_mem hu)))
  exact aux s (le_refl _)

open Polynomial in
theorem fourLeak_multidegree {R : Type*} [CommRing R] [IsDomain R]
    (s : Finset ι) (L : ι → R) (n : ι → ℕ) (Q : R)
    (nz : ∀ j ∈ s, L j ≠ 0) (i : ι) (hi : i ∈ s)
    (S : R →+* Polynomial R) (d : ℕ)
    (at_i : S (L i) = Polynomial.C (L i) * Polynomial.X)
    (other : ∀ j ∈ s, j ≠ i → S (L j) = Polynomial.C (L j))
    (degree : S ((∏ j ∈ s, L j ^ n j) * Q) =
      Polynomial.C ((∏ j ∈ s, L j ^ n j) * Q) * Polynomial.X ^ d) :
    (d < n i → Q = 0) ∧ S Q = Polynomial.C Q * Polynomial.X ^ (d-n i) :=
  fourLeak_degree S _ Q (n i) d
    (Finset.prod_ne_zero_iff.mpr (fun j hj => pow_ne_zero _ (nz j hj)))
    (fourLeak_scale_product s S L n i hi at_i other) degree

#print axioms fourLeak_multi
#print axioms fourLeak_multidegree

end Q484.Crystal
