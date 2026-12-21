import Q484.CrystalFull.JetHeight
import Q484.CrystalFull.JetCentralTransport

namespace Q484.CrystalFull
open MvPolynomial
variable {I J F ι : Type*} [Field F] [CharZero F]

theorem jetIntegral_aeval (A : Subring F) (r : F) (hr : r ∈ A)
    (z : I → MvPolynomial J F) (hz : ∀ i, C r * z i ∈ jetIntegral J A)
    (P : MvPolynomial I F) (hp : P ∈ jetIntegral I A) (N : ℕ) (hN : P.totalDegree ≤ N) :
    C (r^N) * aeval z P ∈ jetIntegral J A := by
  classical
  let R := jetIntegral J A
  have prod (m : I →₀ ℕ) (t : Finset I) :
      C (r^(∑ i ∈ t, m i)) * (∏ i ∈ t, z i ^ m i) ∈ R := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, pow_add, map_mul,
        mul_mul_mul_comm, map_pow, ← mul_pow]
      exact R.mul_mem (R.pow_mem (hz i) _) ih
  rw [P.as_sum, map_sum, Finset.mul_sum]
  apply R.sum_mem
  intro m hm
  have le : (∑ i ∈ m.support, m i) ≤ N := (le_totalDegree hm).trans hN
  have he : r^N = r^(N - ∑ i ∈ m.support, m i) * r^(∑ i ∈ m.support, m i) := by
    rw [← pow_add, Nat.sub_add_cancel le]
  rw [aeval_monomial, he, map_mul C, mul_mul_mul_comm]
  exact R.mul_mem (R.mul_mem (jetIntegral_C A (A.pow_mem hr _))
    (jetIntegral_C A (hp m))) (prod m m.support)

theorem centralTransport_clear (A : Subring F) (Δ : Polynomial F)
    (D : Derivation F (MvPolynomial (HorizontalCoordinates ι) F)
      (MvPolynomial (HorizontalCoordinates ι) F))
    (u b : F) (d r : ℕ) (hr : (r : F) * (Δ.eval 0)⁻¹ ∈ A)
    (h : ∀ i, C ((d : F)*u) * D (X i) ∈ jetIntegral _ A)
    (P : MvPolynomial (HorizontalCoordinates ι) F) (hp : C b * P ∈ jetIntegral _ A)
    (H k : ℕ) (hk : ∀ i, (D (X i)).totalDegree ≤ 1+k) :
    C ((r : F)^(P.totalDegree + H*k) * ((H.factorial : F)*d^H*b)) *
      centralTransport Δ D P u H ∈ jetIntegral _ A := by
  have hv (i : HorizontalCoordinates ι) :
      C (r : F) * jetSpecializeVars (Δ.eval 0)⁻¹ i ∈ jetIntegral _ A := by
    rcases i with i | j
    · exact (jetIntegral _ A).mul_mem (jetIntegral_C A (jet_nat_mem A r)) (jetIntegral_X A i)
    cases j
    · simp [jetSpecializeVars]
    · rw [jetSpecializeVars, ← map_mul]
      exact jetIntegral_C A hr
  have hc := transportPolynomial_clear A D u b d h P hp H
  have hd := (totalDegree_mul (C ((H.factorial : F)*d^H*b)) (transportPolynomial D P u H)).trans
    (Nat.add_le_add (totalDegree_C _).le (transportPolynomial_degree D hk P u H))
  rw [zero_add] at hd
  have ha := jetIntegral_aeval A (r : F) (jet_nat_mem A r) _ hv _ hc _ hd
  rw [map_mul, aeval_C] at ha
  rw [map_mul C, mul_assoc]
  exact ha

end Q484.CrystalFull
