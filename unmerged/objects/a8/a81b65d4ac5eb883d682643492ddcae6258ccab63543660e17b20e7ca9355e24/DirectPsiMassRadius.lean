import Q484.SignedFull.DirectPsiLayerMass
namespace Q484.Signed.Direct
open Q484.Smooth
noncomputable section
variable {V A F I : Type} [Field F] (φ : F →+* ℂ)
variable (P Q : PowerSeries (MvPolynomial V (MvPolynomial A F)))
set_option maxHeartbeats 1200000

def psiRadiusMass (r : ℝ) (H : ℕ) :=
  ∑ h ∈ Finset.range (H+1), psiLayerMass φ P h * r^h

theorem psiRadiusMass_C (p : MvPolynomial V (MvPolynomial A F)) (r : ℝ) (H : ℕ) :
    psiRadiusMass φ (PowerSeries.C p) r H = psiPolyMass φ p := by
  unfold psiRadiusMass psiLayerMass
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [PowerSeries.coeff_C, hi, Ne.symm hi, psiPolyMass]
  · simp

theorem psiRadiusMass_one (r : ℝ) (H : ℕ) :
    psiRadiusMass φ (1 : PowerSeries (MvPolynomial V (MvPolynomial A F))) r H ≤ 1 := by
  rw [← map_one (PowerSeries.C : MvPolynomial V (MvPolynomial A F) →+* _), psiRadiusMass_C]
  simpa using (psiPolyMass_monomial φ (0 : V →₀ ℕ) (1 : MvPolynomial A F)).trans
    (by rw [map_one]; exact simplexMass_one)

variable {r : ℝ}

theorem psiRadiusMass_nonneg (hr : 0 ≤ r) (H : ℕ) : 0 ≤ psiRadiusMass φ P r H :=
  Finset.sum_nonneg fun h _ => mul_nonneg (psiLayerMass_nonneg φ P h) (pow_nonneg hr h)

theorem psiRadiusMass_add (hr : 0 ≤ r) (H : ℕ) :
    psiRadiusMass φ (P+Q) r H ≤ psiRadiusMass φ P r H + psiRadiusMass φ Q r H := by
  unfold psiRadiusMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun h _ => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (psiLayerMass_add φ P Q h) (pow_nonneg hr h)

theorem psiRadiusMass_sum (s : Finset I)
    (f : I → PowerSeries (MvPolynomial V (MvPolynomial A F))) (hr : 0 ≤ r) (H : ℕ) :
    psiRadiusMass φ (∑ i ∈ s, f i) r H ≤ ∑ i ∈ s, psiRadiusMass φ (f i) r H := by
  unfold psiRadiusMass
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun h _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (psiLayerMass_sum φ s f h) (pow_nonneg hr h)

theorem psiRadiusMass_mul (hr : 0 ≤ r) (H : ℕ) :
    psiRadiusMass φ (P*Q) r H ≤ psiRadiusMass φ P r H * psiRadiusMass φ Q r H := by
  classical
  let w := fun p : ℕ × ℕ => (psiLayerMass φ P p.1 * r^p.1) * (psiLayerMass φ Q p.2 * r^p.2)
  have dis : Set.PairwiseDisjoint (↑(Finset.range (H+1)) : Set ℕ) Finset.HasAntidiagonal.antidiagonal := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun p hi hj => hij
      ((Finset.HasAntidiagonal.mem_antidiagonal.mp hi).symm.trans (Finset.HasAntidiagonal.mem_antidiagonal.mp hj))
  unfold psiRadiusMass
  conv_rhs => rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  refine le_trans (b := ∑ h ∈ Finset.range (H+1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal h, w p) ?_ ?_
  · refine Finset.sum_le_sum fun h _ => ?_
    refine (mul_le_mul_of_nonneg_right (psiLayerMass_mul φ P Q h) (pow_nonneg hr h)).trans ?_
    rw [Finset.sum_mul]
    refine le_of_eq (Finset.sum_congr rfl fun p hp => ?_)
    unfold w
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
    ring
  rw [← Finset.sum_biUnion dis, ← Finset.sum_product (f:=w)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (f:=w) ?_ ?_
  · intro p hp
    obtain ⟨h,hh,he⟩ := Finset.mem_biUnion.mp hp
    have ht := Finset.HasAntidiagonal.mem_antidiagonal.mp he
    simp only [Finset.mem_range] at hh
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · intro p _ _
    exact mul_nonneg (mul_nonneg (psiLayerMass_nonneg φ P _) (pow_nonneg hr _))
      (mul_nonneg (psiLayerMass_nonneg φ Q _) (pow_nonneg hr _))

theorem psiRadiusMass_prod (s : Finset I)
    (f : I → PowerSeries (MvPolynomial V (MvPolynomial A F))) (hr : 0 ≤ r) (H : ℕ) :
    psiRadiusMass φ (∏ i ∈ s, f i) r H ≤ ∏ i ∈ s, psiRadiusMass φ (f i) r H := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using psiRadiusMass_one (V:=V) (A:=A) φ r H
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (psiRadiusMass_mul φ _ _ hr H).trans
      (mul_le_mul_of_nonneg_left ih (psiRadiusMass_nonneg φ _ hr H))

theorem psiRadiusMass_pow (hr : 0 ≤ r) (H n : ℕ) :
    psiRadiusMass φ (P^n) r H ≤ psiRadiusMass φ P r H ^ n := by
  simpa using psiRadiusMass_prod φ (Finset.range n) (fun _ => P) hr H

theorem psiRadiusMass_le_two (hr : 0 ≤ r) (H : ℕ) {C : ℝ}
    (hp : ∀ h ≤ H, psiLayerMass φ P h ≤ C^h) (hc : C*r ≤ 1/2) :
    psiRadiusMass φ P r H ≤ 2 := by
  have geo (n : ℕ) : (∑ h ∈ Finset.range n, (1/2:ℝ)^h) = 2 - 2*(1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  refine le_trans (b := ∑ h ∈ Finset.range (H+1), (1/2:ℝ)^h) ?_ ?_
  · refine Finset.sum_le_sum fun h hh => ?_
    have hl := hp h (Nat.le_of_lt_succ (Finset.mem_range.mp hh))
    refine (mul_le_mul_of_nonneg_right hl (pow_nonneg hr h)).trans ?_
    rw [← mul_pow]
    by_cases h0 : h = 0
    · simp [h0]
    have h1 := (psiLayerMass_nonneg φ P 1).trans (hp 1 ((Nat.one_le_iff_ne_zero.mpr h0).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hh))))
    rw [pow_one] at h1
    exact pow_le_pow_left₀ (mul_nonneg h1 hr) hc _
  rw [geo]
  exact sub_le_self _ (by positivity)

theorem psiRadiusMass_half {C : ℝ} (hC : 1 ≤ C) (hp : ∀ h, psiLayerMass φ P h ≤ C^h)
    (H : ℕ) : psiRadiusMass φ P (2*C)⁻¹ H ≤ 2 := by
  have hc : 0 < C := by linarith
  apply psiRadiusMass_le_two φ P (by positivity) H (fun h _ => hp h)
  exact le_of_eq (by field_simp)

theorem psiLayerMass_of_radius {C : ℝ} (hC : 0 < C) (h : ℕ) :
    psiLayerMass φ P h ≤ psiRadiusMass φ P C⁻¹ h * C^h := by
  have le : psiLayerMass φ P h * (C⁻¹)^h ≤ psiRadiusMass φ P C⁻¹ h :=
    Finset.single_le_sum (f:=fun n => psiLayerMass φ P n * (C⁻¹)^n)
      (fun i _ => mul_nonneg (psiLayerMass_nonneg φ P i) (by positivity))
      (Finset.mem_range.mpr (Nat.lt_succ_self h))
  rw [inv_pow, ← div_eq_mul_inv] at le
  exact (div_le_iff₀ (by positivity : 0 < C^h)).mp le

theorem psiLayerMass_pow {B : ℝ} (hb : 1 ≤ B) (hp : ∀ h, psiLayerMass φ P h ≤ B^h)
    (n h : ℕ) : psiLayerMass φ (P^n) h ≤ 2^n * (2*B)^h := by
  have hB : 0 < B := by linarith
  refine (psiLayerMass_of_radius φ (P^n) (by positivity : 0 < 2*B) h).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (psiRadiusMass_pow φ P (by positivity) h n).trans
    (pow_le_pow_left₀ (psiRadiusMass_nonneg φ P (by positivity) h) (psiRadiusMass_half φ P hb hp h) n)

#print axioms psiLayerMass_pow
#print axioms psiRadiusMass_mul
#print axioms psiRadiusMass_pow
#print axioms psiRadiusMass_le_two
end
end Q484.Signed.Direct



