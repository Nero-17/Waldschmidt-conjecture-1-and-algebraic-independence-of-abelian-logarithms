import Q484.MixedFull.JetConvolution
import Q484.HeightGrid.ArchMass

namespace Q484.Signed.Direct
open MvPolynomial Q484.HeightGrid
open scoped Classical
noncomputable section
variable {V F I J S : Type} [Field F] [CharZero F] (σ : F →ₐ[ℚ] ℂ) (R : ℕ)
set_option maxHeartbeats 1800000

private theorem convMassSum {α : Type} (s : Finset α) (p : α → MvPolynomial V F) :
    nodeMass σ R (∑ i ∈ s, p i) ≤ ∑ i ∈ s, nodeMass σ R (p i) := by
  let w := fun d : V →₀ ℕ => ∏ i ∈ d.support, (R:ℝ)^d i
  have hw (d) : 0 ≤ w d := Finset.prod_nonneg fun _ _ => by positivity
  let t := (∑ i ∈ s, p i).support
  unfold nodeMass
  refine le_trans (b := ∑ d ∈ t, ∑ i ∈ s, ‖σ ((p i).coeff d)‖ * w d) ?_ ?_
  · refine Finset.sum_le_sum fun d _ => ?_
    rw [coeff_sum, map_sum, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (hw d)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (show t ⊆ t ∪ (p i).support from Finset.subset_union_left)
    (f := fun d => ‖σ ((p i).coeff d)‖ * w d)
    (fun d _ _ => mul_nonneg (norm_nonneg _) (hw d))).trans (le_of_eq ?_)
  symm
  exact Finset.sum_subset Finset.subset_union_right fun d _ hd =>
    by rw [notMem_support_iff.mp hd, map_zero, norm_zero, zero_mul]

private theorem convMassMono (d : V →₀ ℕ) (c : F) :
    nodeMass σ R (monomial d c) ≤ ‖σ c‖ * ∏ i ∈ d.support, (R:ℝ)^d i := by
  unfold nodeMass
  rw [Finset.sum_eq_single d]
  · simp
  · intro b _ hb
    simp [coeff_monomial, hb, Ne.symm hb]
  · intro hd
    rw [notMem_support_iff.mp hd, map_zero, norm_zero, zero_mul]

private theorem convMassMul (p q : MvPolynomial V F) :
    nodeMass σ R (p*q) ≤ nodeMass σ R p * nodeMass σ R q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  refine (convMassSum σ R _ _).trans ?_
  conv_rhs => unfold nodeMass; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (convMassSum σ R _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [monomial_mul_monomial]
  refine (convMassMono σ R _ _).trans (le_of_eq ?_)
  rw [map_mul, norm_mul, mul_mul_mul_comm ‖σ (p.coeff d)‖ (∏ i ∈ d.support, (R:ℝ)^d i)]
  congr 1
  change (d+e).prod (fun _ n => (R:ℝ)^n) = d.prod (fun _ n => (R:ℝ)^n) * e.prod (fun _ n => (R:ℝ)^n)
  exact Finsupp.prod_add_index' (by simp) (fun _ a b => pow_add _ a b)

theorem jetConvolution_nodeMass {n J : ℕ}
    (P Q : (Fin n → ℕ) → MvPolynomial V F)
    {A B : ℝ} {j : Fin n → ℕ} (hj : ∀ t, j t ≤ J)
    (hp : ∀ i ≤ j, nodeMass σ R (P i) ≤ A)
    (hq : ∀ i ≤ j, nodeMass σ R (Q i) ≤ B) :
    nodeMass σ R (Q484.Mixed.jetConvolution P Q j) ≤ ((J:ℝ)+1)^n * A * B := by
  let f : ↥(Finset.Iic j) → Fin n → Fin (J+1) :=
    fun i t => ⟨i.val t, Nat.lt_succ_of_le (((Finset.mem_Iic.mp i.property) t).trans (hj t))⟩
  have hinj : Function.Injective f := by
    intro i k h
    exact Subtype.ext (funext fun t => congrArg Fin.val (congrFun h t))
  have hcard : (Finset.Iic j).card ≤ (J+1)^n := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hinj
  have ha := (nodeMass_pos₀ _ _ _).trans (hp j le_rfl)
  have hb := (nodeMass_pos₀ _ _ _).trans (hq j le_rfl)
  unfold Q484.Mixed.jetConvolution
  refine (convMassSum σ R _ _).trans (le_trans (b:=∑ _i ∈ Finset.Iic j, A*B) ?_ ?_)
  · refine Finset.sum_le_sum fun i hi => (convMassMul σ R _ _).trans ?_
    exact mul_le_mul (hp (j-i) (fun t => Nat.sub_le (j t) (i t)))
      (hq i (Finset.mem_Iic.mp hi)) (nodeMass_pos₀ _ _ _) ha
  · rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg ha hb)

#print axioms jetConvolution_nodeMass
end
end Q484.Signed.Direct
