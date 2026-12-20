import Q484.CrystalFull.TransportRadical

namespace Q484.Crystal
open Polynomial
variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]
  (δ : Derivation k A A) (I : Ideal A) (hI : ∀ a ∈ I, δ a ∈ I)
  (x : A) (hc : IsCoprime (δ x) (δ (δ x)))
include hI hc
set_option maxHeartbeats 1300000

theorem transport_derivative_mem (P : k[X]) (h : aeval x P ∈ I.radical) :
    aeval x (derivative P) ∈ I.radical := by
  have a := transport_radical δ I hI _ h
  rw [Derivation.map_aeval,smul_eq_mul] at a
  have b := transport_radical δ I hI _ a
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at b
  let y := aeval x (derivative P)
  have e : y^2 * δ (δ x) ∈ I.radical := by
    convert I.radical.sub_mem (I.radical.mul_mem_left y b)
      (I.radical.mul_mem_left (δ y) a) using 1
    unfold y
    ring
  obtain ⟨r,s,hs⟩ := hc
  have f : y^2 ∈ I.radical := by
    convert I.radical.add_mem (I.radical.mul_mem_left (r*y) a)
      (I.radical.mul_mem_left s e) using 1
    change y^2 = r*y*(y*δ x)+s*(y^2*δ (δ x))
    linear_combination -y^2 * hs
  obtain ⟨n,hn⟩ := f
  exact ⟨2*n,by rw [pow_mul]; exact hn⟩

theorem transport_differential_top (P : k[X]) (hp : P ≠ 0) (h : aeval x P ∈ I) :
    I = ⊤ := by
  have aux (Q : k[X]) (hq : Q ≠ 0) (m : aeval x Q ∈ I.radical) : (1:A) ∈ I.radical := by
    induction n : Q.natDegree using Nat.strong_induction_on generalizing Q with
    | ind m₀ ih =>
      by_cases e : derivative Q = 0
      · have c : Q = C (Q.coeff 0) := eq_C_of_derivative_eq_zero e
        have hn : Q.coeff 0 ≠ 0 := fun z => hq (c.trans (by rw [z,map_zero]))
        rw [c,aeval_C] at m
        simpa only [← map_mul,inv_mul_cancel₀ hn,map_one] using
          I.radical.mul_mem_left (algebraMap k A (Q.coeff 0)⁻¹) m
      · exact ih (derivative Q).natDegree (by rw [← n]; exact natDegree_derivative_lt (by intro z; exact e (by rw [eq_C_of_natDegree_eq_zero z,derivative_C]))) _ e
          (transport_derivative_mem δ I hI x hc Q m) rfl
  obtain ⟨n,hn⟩ := aux P hp (Ideal.le_radical h)
  exact (Ideal.eq_top_iff_one I).mpr (by simpa using hn)

end Q484.Crystal





