import Mathlib
namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial

theorem firstFourResidue {O R k K ι : Type*} [CommRing O] [CommRing R] [Field k] [Field K]
    (π : O →+* k) (surj : Function.Surjective π) (f : O →+* R) (red : R →+* K)
    (j : k →+* K) (comm : ∀ x, red (f x) = j (π x))
    (v : Fin 4 → MvPolynomial (Fin 2) K)
    (contains : ∀ i n, (v i).coeff n ∈ Set.range j)
    (u : ι → Fin 4 → MvPolynomial (Fin 2) R)
    (same : ∀ a i, MvPolynomial.map red (u a i) = v i) :
    ∃ w : Fin 4 → MvPolynomial (Fin 2) O, ∀ a i,
      MvPolynomial.map red (u a i) = MvPolynomial.map red (MvPolynomial.map f (w i)) := by
  classical
  choose c hc using contains
  choose l hl using surj
  refine ⟨fun i => ∑ n ∈ (v i).support, monomial n (l (c i n)), ?_⟩
  intro a i
  rw [same]
  simp only [map_sum, MvPolynomial.map_monomial, comm, hl, hc]
  exact MvPolynomial.as_sum (v i)

#print axioms firstFourResidue
end Q484.Crystal.NeroFirstCopy
