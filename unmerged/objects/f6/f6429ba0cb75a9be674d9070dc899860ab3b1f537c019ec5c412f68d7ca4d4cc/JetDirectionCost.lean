import Q484.CrystalFull.JetDerivationNorm
import Q484.CrystalFull.JetDegree
import Q484.CrystalFull.JetDirection
import Q484.CrystalFull.JetCentralRadius

namespace Q484.CrystalFull
open MvPowerSeries
variable {K σ I : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]

theorem jet_iteration_cost (D : Derivation K (MvPolynomial I K) (MvPolynomial I K))
    {A R M : ℝ} (ha : 1 ≤ A) (hr : 0 ≤ R) (hm : 0 ≤ M)
    (h : ∀ i d, ‖(D (MvPolynomial.X i)).coeff d‖ ≤ R)
    {k : ℕ} (hd : ∀ i, (D (MvPolynomial.X i)).totalDegree ≤ 1+k)
    (P : MvPolynomial I K) (hp : ∀ d, ‖P.coeff d‖ ≤ M) (n : ℕ) :
    (∀ d, ‖(D^[n] P).coeff d‖ ≤ R^n * M) ∧
    A^(D^[n] P).totalDegree ≤ A^P.totalDegree * (A^k)^n := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · rw [pow_succ',mul_assoc]
      exact horizontal_coeff_bound D hr (by positivity) h _ ih.1
    · apply (pow_le_pow_right₀ ha (horizontal_degree D hd _)).trans
      rw [pow_add,pow_succ (A^k),← mul_assoc]
      exact mul_le_mul_of_nonneg_right ih.2 (by positivity)

set_option maxHeartbeats 2200000 in
theorem jet_direction_cost (D : σ → Derivation K (MvPolynomial I K) (MvPolynomial I K))
    (g : I → MvPowerSeries (Option σ) K)
    (flow : ∀ j i, pderiv (some j) (g i) = MvPolynomial.aeval g (D j (MvPolynomial.X i)))
    {ρ A R M T : ℝ} (hr : 0 < ρ) (ha : 1 ≤ A) (hR : 0 ≤ R) (hm : 0 ≤ M) (ht : 1 ≤ T)
    (fact : ∀ n : ℕ, ‖(n.factorial : K)⁻¹‖ ≤ T^n)
    (h : ∀ j i d, ‖(D j (MvPolynomial.X i)).coeff d‖ ≤ R)
    {k : ℕ} (hd : ∀ j i, (D j (MvPolynomial.X i)).totalDegree ≤ 1+k)
    (hg : ∀ i n, ‖coeff (Finsupp.single none n) (g i)‖ * ρ^n ≤ A)
    (P : MvPolynomial I K) (hp : ∀ d, ‖P.coeff d‖ ≤ M)
    (m : Option σ →₀ ℕ) (hz : m none = 0) (t : ℕ) :
    ‖coeff (m + Finsupp.single none t) (MvPolynomial.aeval g P)‖ * ρ^t ≤
      M * A^P.totalDegree * (T*R*A^k)^m.degree := by
  classical
  induction m using Finsupp.induction generalizing P M with
  | zero =>
    rw [zero_add,map_zero,pow_zero,mul_one]
    exact central_eval P g hr ha hp hg t
  | single_add j n m hj hn ih =>
    cases j with
    | none => simp [hn] at hz
    | some j =>
      have hm0 : m none = 0 := by simpa using hz
      have hmj : (m + Finsupp.single none t : Option σ →₀ ℕ) (some j) = 0 := by
        simp [Finsupp.notMem_support_iff.mp hj]
      obtain ⟨hc,hdeg⟩ := jet_iteration_cost (D j) ha hR hm (h j) (hd j) P hp n
      have hbound := ih (M := R^n*M) (by positivity) ((D j)^[n] P) hc hm0
      rw [jet_direction_coeff (some j) (D j) g (flow j) P _ hmj n] at hbound
      have hne : (n.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      rw [add_assoc,add_comm (Finsupp.single (some j) n),map_add,Finsupp.degree_single]
      calc
        _ = ‖coeff (m + Finsupp.single none t + Finsupp.single (some j) n)
            (MvPolynomial.aeval g P) * (n.factorial : K)‖ * ρ^t * ‖(n.factorial : K)⁻¹‖ := by
              rw [norm_mul,norm_inv]
              have : ‖(n.factorial : K)‖ ≠ 0 := norm_ne_zero_iff.mpr hne
              field_simp
        _ ≤ (R^n*M * (A^P.totalDegree * (A^k)^n) * (T*R*A^k)^m.degree) * T^n := by
          apply mul_le_mul _ (fact n) (norm_nonneg _) (by positivity)
          exact hbound.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdeg (by positivity)) (by positivity))
        _ = _ := by rw [pow_add,mul_pow,mul_pow]; ring

end Q484.CrystalFull

