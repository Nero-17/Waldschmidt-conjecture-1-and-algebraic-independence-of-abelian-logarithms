import Q484.CrystalFull.JetFiniteDirection
import Q484.CrystalFull.JetTransportAtPoint

namespace Q484.Katz
open Q484.CrystalFull MvPowerSeries
variable {σ I F : Type*} [Field F] [CharZero F]

private theorem entry77_direction_eval (j : σ) (D : Derivation F (MvPolynomial I F) (MvPolynomial I F))
    (g : I → MvPowerSeries (σ) F)
    (flow : ∀ i, pderiv j (g i) = MvPolynomial.aeval g (D (MvPolynomial.X i)))
    (P : MvPolynomial I F) :
    pderiv j (MvPolynomial.aeval g P) = MvPolynomial.aeval g (D P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    change pderiv j (MvPolynomial.aeval g (algebraMap F (MvPolynomial I F) a)) =
      MvPolynomial.aeval g (D (algebraMap F (MvPolynomial I F) a))
    rw [AlgHom.commutes,Derivation.map_algebraMap,Derivation.map_algebraMap,map_zero]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,Derivation.leibniz,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hp,MvPolynomial.aeval_X,flow]

private theorem entry77_direction_coeff (j : σ) (D : Derivation F (MvPolynomial I F) (MvPolynomial I F))
    (g : I → MvPowerSeries (σ) F)
    (flow : ∀ i, pderiv j (g i) = MvPolynomial.aeval g (D (MvPolynomial.X i)))
    (P : MvPolynomial I F) (d : σ →₀ ℕ) (hd : d j = 0) (n : ℕ) :
    coeff d (MvPolynomial.aeval g (D^[n] P)) =
      coeff (d + Finsupp.single j n) (MvPolynomial.aeval g P) * (n.factorial : F) := by
  classical
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih,← entry77_direction_eval j D g flow,coeff_pderiv,
      Finsupp.add_apply,hd,Finsupp.single_eq_same,zero_add,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_succ,add_assoc,← Finsupp.single_add]
    ring


variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
set_option maxHeartbeats 2400000

private theorem entry77_direction_cost (D : σ → Derivation K (MvPolynomial I K) (MvPolynomial I K))
    (g : I → MvPowerSeries σ K)
    (flow : ∀ j i, pderiv j (g i) = MvPolynomial.aeval g (D j (MvPolynomial.X i)))
    {A R M T : ℝ} (ha : 1 ≤ A) (hR : 0 ≤ R) (hm : 0 ≤ M) (ht : 1 ≤ T)
    (fact : ∀ n : ℕ, ‖(n.factorial : K)⁻¹‖ ≤ T^n)
    (h : ∀ j i d, ‖(D j (MvPolynomial.X i)).coeff d‖ ≤ R)
    {k : ℕ} (hd : ∀ j i, (D j (MvPolynomial.X i)).totalDegree ≤ 1+k)
    (hg : ∀ i, ‖constantCoeff (g i)‖ ≤ A)
    (P : MvPolynomial I K) (hp : ∀ d, ‖P.coeff d‖ ≤ M)
    (m : σ →₀ ℕ) :
    ‖coeff m (MvPolynomial.aeval g P)‖ ≤ M * A^P.totalDegree * (T*R*A^k)^m.degree := by
  classical
  induction m using Finsupp.induction generalizing P M with
  | zero =>
    let r : JetRadius σ := {
      weight := fun d => (0:ℝ)^d.degree
      zero := by simp
      nonnegative := by intros; positivity
      add := by intros; rw [map_add,pow_add] }
    have hb (i : I) : r.Bound (g i) A := by
      intro d
      by_cases h0 : d = 0
      · simpa [h0,r] using hg i
      have hn : d.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff d).mp h0
      simp only [r,zero_pow hn,mul_zero]
      exact zero_le_one.trans ha
    rw [map_zero,pow_zero,mul_one]
    have hb' := JetRadius.eval P g ha hp hb 0
    rw [r.zero,mul_one] at hb'
    exact hb'
  | single_add j n m hj hn ih =>
      have hmj : m j = 0 := Finsupp.notMem_support_iff.mp hj
      obtain ⟨hc,hdeg⟩ := jet_iteration_cost (D j) ha hR hm (h j) (hd j) P hp n
      have hbound := ih (M := R^n*M) (by positivity) ((D j)^[n] P) hc
      rw [entry77_direction_coeff j (D j) g (flow j) P _ hmj n] at hbound
      have hne : (n.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      rw [add_comm (Finsupp.single j n),map_add,Finsupp.degree_single]
      calc
        _ = ‖coeff (m + Finsupp.single j n)
            (MvPolynomial.aeval g P) * (n.factorial : K)‖ * ‖(n.factorial : K)⁻¹‖ := by
              rw [← norm_mul,mul_assoc,mul_inv_cancel₀ hne,mul_one]
        _ ≤ (R^n*M * (A^P.totalDegree * (A^k)^n) * (T*R*A^k)^m.degree) * T^n := by
          apply mul_le_mul _ (fact n) (norm_nonneg _) (by positivity)
          exact hbound.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdeg (by positivity)) (by positivity))
        _ = _ := by rw [pow_add,mul_pow,mul_pow]; ring

theorem entry77FixedFlow [Finite σ] [Finite I]
    (D : σ → Derivation K (MvPolynomial I K) (MvPolynomial I K)) {A : ℝ} (ha : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : I → MvPowerSeries σ K,
      (∀ j i, pderiv j (g i) = MvPolynomial.aeval g (D j (MvPolynomial.X i))) →
      (∀ i, ‖constantCoeff (g i)‖ ≤ A) →
      ∀ i (d : σ →₀ ℕ), ‖coeff d (g i)‖ ≤ (2:ℝ)^(C*((d.degree:ℝ)+1)) := by
  classical
  obtain ⟨R,k,hR,h,hd⟩ := finite_direction_bounds D
  obtain ⟨T,ht,hf⟩ := jetFactorial K
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max A (T*R*A^k)) (by norm_num : (1:ℝ)<2)
  refine ⟨n,by positivity,?_⟩
  intro g flow hg i d
  have hp : ∀ e, ‖(MvPolynomial.X i : MvPolynomial I K).coeff e‖ ≤ (1:ℝ) := by
    intro e
    rw [MvPolynomial.coeff_X]
    split <;> simp
  have hb := entry77_direction_cost D g flow ha hR zero_le_one ht hf h hd hg
    (MvPolynomial.X i) hp d
  rw [MvPolynomial.aeval_X,MvPolynomial.totalDegree_X,pow_one,one_mul] at hb
  refine hb.trans ?_
  rw [← Nat.cast_succ,← Nat.cast_mul,Real.rpow_natCast,pow_mul,pow_succ',mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (le_max_right _ _ |>.trans hn.le) _)
    (le_max_left _ _ |>.trans hn.le) (by positivity) (by positivity)

#print axioms entry77FixedFlow
end Q484.Katz
