import Mathlib

namespace Q484.Crystal
variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]
  (δ : Derivation k A A) (I : Ideal A) (hI : ∀ a ∈ I, δ a ∈ I)
include hI

theorem transport_radical_aux (x : A) (n : ℕ) :
    ∀ m : ℕ, x^n * (δ x)^m ∈ I → (δ x)^(m+2*n) ∈ I := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro m h
    have e := I.mul_mem_left (δ x) (hI _ h)
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_add] at e
    have t : δ x * (x^(n+1) * δ ((δ x)^m)) ∈ I := by
      cases m with
      | zero => simp
      | succ m =>
        rw [Derivation.leibniz_pow,smul_eq_mul]
        convert I.mul_mem_left (((m+1:ℕ):A)*δ (δ x)) h using 1
        simp only [nsmul_eq_mul,Nat.add_sub_cancel,pow_succ]
        ring
    have e' := (I.add_mem_iff_right t).mp e
    rw [Derivation.leibniz_pow] at e'
    have h' : x^n * (δ x)^(m+2) ∈ I := by
      have u : IsUnit (((n+1:ℕ):A)) := by
        simpa using (show IsUnit (((n+1:ℕ):k)) from
          isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero n)).map (algebraMap k A)
      obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp u
      convert I.mul_mem_left z e' using 1
      simp only [nsmul_eq_mul,Nat.add_sub_cancel,smul_eq_mul,pow_add]
      linear_combination -x^n*(δ x)^m*(δ x)^2 * hz
    convert ih (m+2) h' using 2
    omega

theorem transport_radical (x : A) (hx : x ∈ I.radical) : δ x ∈ I.radical := by
  obtain ⟨n,hn⟩ := hx
  exact ⟨_,transport_radical_aux δ I hI x n 0 (by simpa using hn)⟩

end Q484.Crystal

