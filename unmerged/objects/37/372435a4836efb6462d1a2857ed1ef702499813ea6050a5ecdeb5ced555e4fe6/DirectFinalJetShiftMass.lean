import Q484.SignedFull.DirectFinalJetTranslation
import Q484.HeightGrid.ArchMass

namespace Q484.Signed.Direct
open MvPolynomial Q484.HeightGrid
open scoped Classical
noncomputable section
variable {V F I J S : Type} [Field F] [CharZero F] (σ : F →ₐ[ℚ] ℂ) (R : ℕ)
set_option maxHeartbeats 1800000

private theorem shiftSum {α : Type} (s : Finset α) (p : α → MvPolynomial V F) :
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

private theorem shiftMono (d : V →₀ ℕ) (c : F) :
    nodeMass σ R (monomial d c) ≤ ‖σ c‖ * ∏ i ∈ d.support, (R:ℝ)^d i := by
  unfold nodeMass
  rw [Finset.sum_eq_single d]
  · simp
  · intro b _ hb
    simp [coeff_monomial, hb, Ne.symm hb]
  · intro hd
    rw [notMem_support_iff.mp hd, map_zero, norm_zero, zero_mul]

private theorem shiftMul (p q : MvPolynomial V F) :
    nodeMass σ R (p*q) ≤ nodeMass σ R p * nodeMass σ R q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  refine (shiftSum σ R _ _).trans ?_
  conv_rhs => unfold nodeMass; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (shiftSum σ R _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [monomial_mul_monomial]
  refine (shiftMono σ R _ _).trans (le_of_eq ?_)
  rw [map_mul, norm_mul, mul_mul_mul_comm ‖σ (p.coeff d)‖ (∏ i ∈ d.support, (R:ℝ)^d i)]
  congr 1
  change (d+e).prod (fun _ n => (R:ℝ)^n) = d.prod (fun _ n => (R:ℝ)^n) * e.prod (fun _ n => (R:ℝ)^n)
  exact Finsupp.prod_add_index' (by simp) (fun _ a b => pow_add _ a b)

private theorem shiftC (c : F) : nodeMass σ R (C c : MvPolynomial V F) ≤ ‖σ c‖ := by
  simpa using shiftMono σ R (0 : V →₀ ℕ) c

private theorem shiftProd (s : Finset V) (p : V → MvPolynomial V F) (b : V → ℝ)
    (h : ∀ i, nodeMass σ R (p i) ≤ b i) :
    nodeMass σ R (∏ i ∈ s, p i) ≤ ∏ i ∈ s, b i := by
  induction s using Finset.induction_on with
  | empty => simpa using shiftC (V:=V) σ R 1
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (shiftMul σ R _ _).trans (mul_le_mul (h i) ih (nodeMass_pos₀ ..)
      ((nodeMass_pos₀ ..).trans (h i)))

theorem finalJetTranslate_nodeMass (L : ℕ) (P : MvPolynomial (FinalParam I J S) F) :
    nodeMass σ R (finalJetTranslate L P) ≤ nodeMass σ (R+2*L) P := by
  let z := fun i : FinalParam I J S => X i + (finalJetOffset L i : MvPolynomial (FinalParam I J S) F)
  have hz (i) : nodeMass σ R (z i) ≤ ((R+2*L:ℕ):ℝ) := by
    have hx : nodeMass σ R (X i) ≤ (R:ℝ) := by
      simpa [MvPolynomial.X,Finsupp.support_single_ne_zero] using shiftMono σ R (Finsupp.single i 1) 1
    have hc : nodeMass σ R (finalJetOffset L i : MvPolynomial (FinalParam I J S) F) ≤ ((2*L:ℕ):ℝ) := by
      have he : finalJetOffset L i ≤ 2*L := by
        cases i <;> simp [finalJetOffset] <;> split <;> simp
      simpa using (shiftC (V:=FinalParam I J S) σ R (finalJetOffset L i : F)).trans
        (show ‖σ (finalJetOffset L i : F)‖ ≤ ((2*L:ℕ):ℝ) by
          rw [map_natCast, Complex.norm_natCast]; exact_mod_cast he)
    have ha := shiftSum σ R Finset.univ (fun b : Bool =>
      if b then X i else (finalJetOffset L i : MvPolynomial (FinalParam I J S) F))
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at ha
    rw [Nat.cast_add]
    exact ha.trans (add_le_add hx hc)
  conv_lhs => rw [P.as_sum,map_sum]
  refine (shiftSum σ R _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  change nodeMass σ R (eval₂ C z (monomial d (P.coeff d))) ≤ _
  rw [eval₂_monomial]
  refine (shiftMul σ R _ _).trans (mul_le_mul (shiftC σ R _) ?_ (nodeMass_pos₀ ..) (norm_nonneg _))
  change nodeMass σ R (∏ i ∈ d.support, z i ^ d i) ≤ _
  refine shiftProd σ R _ _ _ fun i => ?_
  induction d i with
  | zero => simpa using shiftC (V:=FinalParam I J S) σ R 1
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (shiftMul σ R _ _).trans (mul_le_mul ih (hz i) (nodeMass_pos₀ ..) (by positivity))

#print axioms finalJetTranslate_nodeMass
end
end Q484.Signed.Direct
