import Q484.CrystalFull.JetGauss

namespace Q484.CrystalFull
open MvPolynomial

variable {I K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    (D : Derivation K (MvPolynomial I K) (MvPolynomial I K))

omit [CharZero K] in
private theorem horizontal_sum {ι : Type*} (s : Finset ι) (f : ι → K)
    {A : ℝ} (ha : 0 ≤ A) (h : ∀ i ∈ s, ‖f i‖ ≤ A) : ‖∑ i ∈ s, f i‖ ≤ A := by
  simpa only [mul_one] using jet_sum_weight s f zero_le_one ha
    (fun i hi => by simpa only [mul_one] using h i hi)

private def NormPair (A : ℝ) (P : MvPolynomial I K) : Prop :=
  (∀ d, ‖P.coeff d‖ ≤ 1) ∧ (∀ d, ‖(D P).coeff d‖ ≤ A)

private theorem normPair_mul {A : ℝ} (ha : 0 ≤ A) {P Q : MvPolynomial I K}
    (hp : NormPair D A P) (hq : NormPair D A Q) : NormPair D A (P*Q) := by
  classical
  have mul (F G : MvPolynomial I K) {B : ℝ} (hb : 0 ≤ B)
      (hf : ∀ d, ‖F.coeff d‖ ≤ 1) (hg : ∀ d, ‖G.coeff d‖ ≤ B) (d : I →₀ ℕ) :
      ‖(F*G).coeff d‖ ≤ B := by
    rw [MvPolynomial.coeff_mul]
    refine horizontal_sum _ _ hb fun i _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf i.1)).trans (hg i.2)
  refine ⟨mul P Q zero_le_one hp.1 hq.1, fun d => ?_⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  change ‖(P * D Q).coeff d + (Q * D P).coeff d‖ ≤ A
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (mul P (D Q) ha hp.1 hq.2 d) (mul Q (D P) ha hq.1 hp.2 d))

theorem horizontal_coeff_bound {A M : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ M)
    (h : ∀ i d, ‖(D (MvPolynomial.X i)).coeff d‖ ≤ A)
    (P : MvPolynomial I K) (hp : ∀ d, ‖P.coeff d‖ ≤ M) :
    ∀ d, ‖(D P).coeff d‖ ≤ A*M := by
  classical
  have one : NormPair D A 1 := by
    constructor
    · intro d
      rw [coeff_one]
      split <;> simp
    · intro d
      simpa using ha
  have powers (i : I) (n : ℕ) : NormPair D A (X i ^ n) := by
    induction n with
    | zero => simpa using one
    | succ n ih =>
      rw [pow_succ]
      refine normPair_mul D ha ih ⟨?_, h i⟩
      intro d
      rw [coeff_X]
      split <;> simp
  have prod (m : I →₀ ℕ) (s : Finset I) : NormPair D A (∏ i ∈ s, X i ^ m i) := by
    induction s using Finset.induction_on with
    | empty => simpa using one
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact normPair_mul D ha (powers i _) ih
  have hid : eval₂Hom (C : K →+* MvPolynomial I K) X = RingHom.id _ := by
    apply ringHom_ext <;> intro i <;> simp
  intro d
  conv_lhs => rw [← RingHom.id_apply P, ← hid, P.as_sum]
  rw [map_sum, map_sum, MvPolynomial.coeff_sum]
  refine horizontal_sum _ _ (mul_nonneg ha hm) fun m _ => ?_
  have hz : D (C (P.coeff m)) = 0 := D.map_algebraMap (P.coeff m)
  rw [eval₂Hom_monomial, Derivation.leibniz, hz, smul_zero, add_zero,
    smul_eq_mul, coeff_C_mul, norm_mul, mul_comm A]
  exact mul_le_mul (hp m) ((prod m m.support).2 d) (norm_nonneg _) hm

end Q484.CrystalFull
