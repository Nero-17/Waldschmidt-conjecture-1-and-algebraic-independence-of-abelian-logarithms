
import Q484.HeightGrid.ArchMass

namespace Q484.Signed.Direct
open MvPolynomial Q484.HeightGrid
open scoped Classical
noncomputable section
variable {V F I J S : Type} [Field F] [CharZero F] (σ : F →ₐ[ℚ] ℂ) (R : ℕ)
set_option maxHeartbeats 1800000

private theorem specializeSum {α : Type} (s : Finset α) (p : α → MvPolynomial V F) :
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

private theorem specializeMono (d : V →₀ ℕ) (c : F) :
    nodeMass σ R (monomial d c) ≤ ‖σ c‖ * ∏ i ∈ d.support, (R:ℝ)^d i := by
  unfold nodeMass
  rw [Finset.sum_eq_single d]
  · simp
  · intro b _ hb
    simp [coeff_monomial, hb, Ne.symm hb]
  · intro hd
    rw [notMem_support_iff.mp hd, map_zero, norm_zero, zero_mul]

private theorem specializeMul (p q : MvPolynomial V F) :
    nodeMass σ R (p*q) ≤ nodeMass σ R p * nodeMass σ R q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  refine (specializeSum σ R _ _).trans ?_
  conv_rhs => unfold nodeMass; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (specializeSum σ R _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [monomial_mul_monomial]
  refine (specializeMono σ R _ _).trans (le_of_eq ?_)
  rw [map_mul, norm_mul, mul_mul_mul_comm ‖σ (p.coeff d)‖ (∏ i ∈ d.support, (R:ℝ)^d i)]
  congr 1
  change (d+e).prod (fun _ n => (R:ℝ)^n) = d.prod (fun _ n => (R:ℝ)^n) * e.prod (fun _ n => (R:ℝ)^n)
  exact Finsupp.prod_add_index' (by simp) (fun _ a b => pow_add _ a b)

private theorem specializeC (c : F) : nodeMass σ R (C c : MvPolynomial V F) ≤ ‖σ c‖ := by
  simpa using specializeMono σ R (0 : V →₀ ℕ) c

private theorem specializeProd {A : Type} (s : Finset A) (p : A → MvPolynomial V F) (b : A → ℝ)
    (h : ∀ i, nodeMass σ R (p i) ≤ b i) :
    nodeMass σ R (∏ i ∈ s, p i) ≤ ∏ i ∈ s, b i := by
  induction s using Finset.induction_on with
  | empty => simpa using specializeC (V:=V) σ R 1
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (specializeMul σ R _ _).trans (mul_le_mul (h i) ih (nodeMass_pos₀ ..)
      ((nodeMass_pos₀ ..).trans (h i)))

theorem finalJetSpecialize_nodeMass {A : Type} (B : ℕ) (z : A → F)
    (hz : ∀ i, ‖σ (z i)‖ ≤ (B:ℝ)) (P : MvPolynomial (A ⊕ V) F) :
    nodeMass σ R (aeval (Sum.elim (C ∘ z) X) P : MvPolynomial V F) ≤
      nodeMass σ (max R B) P := by
  let v : A ⊕ V → MvPolynomial V F := Sum.elim (C ∘ z) X
  have hv (i) : nodeMass σ R (v i) ≤ ((max R B:ℕ):ℝ) := by
    cases i with
    | inl a => exact (specializeC σ R (z a)).trans ((hz a).trans (Nat.cast_le.mpr (le_max_right _ _)))
    | inr b =>
      have hx : nodeMass σ R (X b) ≤ (R:ℝ) := by
        simpa [MvPolynomial.X,Finsupp.support_single_ne_zero] using specializeMono σ R (Finsupp.single b 1) 1
      exact hx.trans (Nat.cast_le.mpr (le_max_left _ _))
  have hpow (i) (n : ℕ) : nodeMass σ R ((v i)^n) ≤ ((max R B:ℕ):ℝ)^n := by
    induction n with
    | zero => simpa using specializeC (V:=V) σ R 1
    | succ n ih =>
      rw [pow_succ,pow_succ]
      exact (specializeMul σ R _ _).trans (mul_le_mul ih (hv i) (nodeMass_pos₀ ..) (by positivity))
  conv_lhs => rw [P.as_sum,map_sum]
  refine (specializeSum σ R _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  change nodeMass σ R (eval₂ C v (monomial d (P.coeff d))) ≤ _
  rw [eval₂_monomial]
  exact (specializeMul σ R _ _).trans (mul_le_mul (specializeC σ R _)
    (specializeProd σ R _ _ _ (fun i => hpow i (d i))) (nodeMass_pos₀ ..) (norm_nonneg _))

#print axioms finalJetSpecialize_nodeMass
end
end Q484.Signed.Direct
