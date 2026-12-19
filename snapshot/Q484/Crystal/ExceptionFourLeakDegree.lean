import Q484.Crystal.ExceptionFourLeak

namespace Q484.Crystal
open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]

/-- An auxiliary polynomial variable scales just the selected group of
coordinates. The same lemma applies to parameters and to point variables. -/
theorem fourLeak_degree (S : R →+* Polynomial R) (D Q : R) (r d : ℕ)
    (nz : D ≠ 0) (hd : S D = C D * X ^ r)
    (hp : S (D * Q) = C (D * Q) * X ^ d) :
    (d < r → Q = 0) ∧ S Q = C Q * X ^ (d-r) := by
  have eq : X ^ r * S Q = C Q * X ^ d := by
    apply mul_left_cancel₀ (show C D ≠ 0 from C_ne_zero.mpr nz)
    rw [← mul_assoc, ← hd, ← map_mul, hp, map_mul, mul_assoc]
  by_cases h : d < r
  · have e : X ^ (r-d) * S Q = C Q := by
      apply mul_left_cancel₀ (pow_ne_zero d (X_ne_zero : (X : Polynomial R) ≠ 0))
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h.le, eq, mul_comm]
    have hq : Q = 0 := by
      have he := congrArg (evalRingHom (0 : R)) e
      simpa [zero_pow (Nat.sub_pos_of_lt h).ne'] using he.symm
    exact ⟨fun _ => hq, by simp [hq]⟩
  refine ⟨fun z => (h z).elim, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero r (X_ne_zero : (X : Polynomial R) ≠ 0))
  rw [eq, mul_left_comm (X^r) (C Q), ← pow_add, Nat.add_sub_of_le (not_lt.mp h)]

theorem fourLeak_low_degree (t j h l M : ℕ) (hj : j ≤ t) (hh : 2*h ≤ l)
    (hm : l + 2*j ≤ M + t) :
    let J := min t (j+h)
    let s := l - 2*h
    t - J = t-j-h ∧ (t-J ≤ s → (s-(t-J))+J ≤ M) := by
  dsimp
  omega

theorem fourLeak_scale_product {ι : Type*} (s : Finset ι)
    (S : R →+* Polynomial R) (L : ι → R) (n : ι → ℕ) (i : ι) (hi : i ∈ s)
    (at_i : S (L i) = C (L i) * X)
    (other : ∀ j ∈ s, j ≠ i → S (L j) = C (L j)) :
    S (∏ j ∈ s, L j ^ n j) = C (∏ j ∈ s, L j ^ n j) * X ^ n i := by
  classical
  have he : S (∏ j ∈ s.erase i, L j ^ n j) = C (∏ j ∈ s.erase i, L j ^ n j) := by
    rw [map_prod,map_prod]
    apply Finset.prod_congr rfl
    intro j hj
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hj
    rw [map_pow,map_pow,other j hmem hne]
  rw [← Finset.mul_prod_erase s _ hi, map_mul, he, map_pow, at_i, mul_pow, map_mul, map_pow]
  ring

#print axioms fourLeak_degree
#print axioms fourLeak_low_degree
#print axioms fourLeak_scale_product

end Q484.Crystal
