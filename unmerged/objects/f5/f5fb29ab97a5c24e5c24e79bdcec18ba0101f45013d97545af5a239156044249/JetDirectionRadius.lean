import Q484.CrystalFull.JetDirectionCost
import Q484.CrystalFull.JetFactorial

namespace Q484.CrystalFull
open MvPowerSeries
variable {K σ I : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]

theorem mixedJet_of_directions (D : σ → Derivation K (MvPolynomial I K) (MvPolynomial I K))
    (g : I → MvPowerSeries (Option σ) K)
    (flow : ∀ j i, pderiv (some j) (g i) = MvPolynomial.aeval g (D j (MvPolynomial.X i)))
    {ρ A R T δ : ℝ} (hr : 0 < ρ) (ha : 1 ≤ A) (hR : 0 ≤ R) (ht : 1 ≤ T)
    (fact : ∀ n : ℕ, ‖(n.factorial : K)⁻¹‖ ≤ T^n)
    (h : ∀ j i d, ‖(D j (MvPolynomial.X i)).coeff d‖ ≤ R)
    {k : ℕ} (hd : ∀ j i, (D j (MvPolynomial.X i)).totalDegree ≤ 1+k)
    (hg : ∀ i n, ‖coeff (Finsupp.single none n) (g i)‖ * ρ^n ≤ A)
    (hδ : 0 < δ) (small : T*R*A^k * δ ≤ 1) :
    ∀ i, (mixedJetRadius ρ δ hr hδ).Bound (g i) A := by
  classical
  intro i d
  let m := d.erase none
  have hm : m none = 0 := Finsupp.erase_same
  have eq : m + Finsupp.single none (d none) = d := by
    ext j
    cases j <;> simp [m]
  have hp : ∀ e, ‖(MvPolynomial.X i : MvPolynomial I K).coeff e‖ ≤ (1:ℝ) := by
    intro e
    rw [MvPolynomial.coeff_X]
    split <;> simp
  have hb := jet_direction_cost D g flow hr ha hR zero_le_one ht fact h hd hg
    (MvPolynomial.X i) hp m hm (d none)
  rw [MvPolynomial.aeval_X,MvPolynomial.totalDegree_X,pow_one,one_mul] at hb
  have hw := mixedJetWeight hr hδ m hm (d none)
  rw [eq] at hw hb
  rw [hw,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hb (pow_nonneg hδ.le m.degree)).trans
  rw [mul_assoc,← mul_pow]
  exact mul_le_of_le_one_right (zero_le_one.trans ha) (pow_le_one₀ (by positivity) small)

theorem jet_radius_exists (D : σ → Derivation K (MvPolynomial I K) (MvPolynomial I K))
    {ρ A R : ℝ} (hr : 0 < ρ) (ha : 1 ≤ A) (hR : 0 ≤ R)
    (h : ∀ j i d, ‖(D j (MvPolynomial.X i)).coeff d‖ ≤ R)
    {k : ℕ} (hd : ∀ j i, (D j (MvPolynomial.X i)).totalDegree ≤ 1+k) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ, δ ≤ 1 ∧ ∀ g : I → MvPowerSeries (Option σ) K,
      (∀ j i, pderiv (some j) (g i) = MvPolynomial.aeval g (D j (MvPolynomial.X i))) →
      (∀ i n, ‖coeff (Finsupp.single none n) (g i)‖ * ρ^n ≤ A) →
      ∀ i, (mixedJetRadius ρ δ hr hδ).Bound (g i) A := by
  obtain ⟨T,ht,hf⟩ := jetFactorial K
  have pos : 0 < 1+T*R*A^k := by positivity
  refine ⟨(1+T*R*A^k)⁻¹,inv_pos.mpr pos,inv_le_one_of_one_le₀ (by
    exact le_add_of_nonneg_right (by positivity)),fun g f hg => ?_⟩
  apply mixedJet_of_directions D g f hr ha hR ht hf h hd hg
  rw [← div_eq_mul_inv]
  exact (div_le_one pos).mpr (le_add_of_nonneg_left zero_le_one)

end Q484.CrystalFull
