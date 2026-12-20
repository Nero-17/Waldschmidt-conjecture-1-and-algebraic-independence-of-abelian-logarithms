import Q484.MixedSlots.ThreeGridSpecDegreeN6
namespace Q484.ChartPhysical
open MvPolynomial
set_option maxHeartbeats 2600000
variable {Vars ι K F : Type} [Field K] [Field F] [Algebra K F]
theorem threeGridSpecBoundN6 (τ : F →+* ℂ) (x : Vars → ℤ)
    (q : MvPolynomial (Vars ⊕ (ι × Fin 3)) K) {B : ℕ}
    (hx : ∀ i, ‖(x i : ℂ)‖ ≤ (2:ℝ)^B) (j : (ι × Fin 3) →₀ ℕ) :
    ‖τ ((threeGridManySpecializeN6 F x q).coeff j)‖ ≤
      (∑ i ∈ q.support, ‖τ (algebraMap K F (q.coeff i))‖) * ((2:ℝ)^B)^q.totalDegree := by
  classical
  let t : Vars ⊕ (ι × Fin 3) → MvPolynomial (ι × Fin 3) F :=
    Sum.elim (fun a => C (x a : F)) X
  let f : K →+* MvPolynomial (ι × Fin 3) F := C.comp (algebraMap K F)
  let W := (2:ℝ)^B
  have hw : 1 ≤ W := one_le_pow₀ (by norm_num)
  have term (i : Vars ⊕ (ι × Fin 3)) (n : ℕ) :
      ∃ a c, t i ^ n = monomial a c ∧ ‖τ c‖ ≤ W^n := by
    cases i with
    | inl i =>
      refine ⟨0,(x i : F)^n,?_,?_⟩
      · change (C (x i : F))^n = C _
        rw [map_pow]
      · rw [map_pow,map_intCast,norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _
    | inr i =>
      refine ⟨Finsupp.single i n,1,?_,?_⟩
      · exact X_pow_eq_monomial
      · rw [map_one,norm_one]; exact one_le_pow₀ hw
  have hp (i : (Vars ⊕ (ι × Fin 3)) →₀ ℕ) (s : Finset (Vars ⊕ (ι × Fin 3))) :
      ∃ a c, (∏ l ∈ s, t l ^ i l) = monomial a c ∧ ‖τ c‖ ≤ W^(∑ l ∈ s, i l) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,1,by simp,by simp⟩
    | @insert l s hl ih =>
      obtain ⟨a,c,hc,hc'⟩ := ih
      obtain ⟨b,r,hr,hr'⟩ := term l (i l)
      refine ⟨b+a,r*c,?_,?_⟩
      · rw [Finset.prod_insert hl,hr,hc,monomial_mul]
      · rw [Finset.sum_insert hl,pow_add,map_mul,norm_mul]
        exact mul_le_mul hr' hc' (norm_nonneg _) (by unfold W; positivity)
  change ‖τ ((eval₂Hom f t q).coeff j)‖ ≤ _
  conv_lhs => rw [q.as_sum]
  rw [map_sum,coeff_sum,map_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  obtain ⟨a,c,he,hc⟩ := hp i i.support
  rw [eval₂Hom_monomial]
  unfold Finsupp.prod
  rw [he]
  change ‖τ ((monomial 0 (algebraMap K F (q.coeff i)) * monomial a c).coeff j)‖ ≤ _
  rw [monomial_mul,coeff_monomial]
  split
  · rw [map_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (hc.trans (pow_le_pow_right₀ hw (le_totalDegree hi))) (norm_nonneg _)
  · rw [map_zero,norm_zero]; positivity
theorem threeGridSpecBudgetN6 [Fintype Vars] [Fintype ι] (τ : F →+* ℂ) (x : Vars → ℤ)
    (q : MvPolynomial (Vars ⊕ (ι × Fin 3)) K) {B D H R : ℕ}
    (hx : ∀ i, ‖(x i : ℂ)‖ ≤ (2:ℝ)^B) (hd : q.totalDegree ≤ D)
    (hq : ∀ i ∈ q.support, ‖τ (algebraMap K F (q.coeff i))‖ ≤ (2:ℝ)^H) :
    let p := threeGridManySpecializeN6 F x q
    (∑ j ∈ p.support, ‖τ (p.coeff j)‖) * ((2:ℝ)^R)^p.totalDegree ≤
      (2:ℝ)^(D * Fintype.card (ι × Fin 3) +
        (D * Fintype.card (Vars ⊕ (ι × Fin 3)) + H + B * D) + R * D) := by
  intro p
  refine threeGridCoeffN6 τ p ((threeGridSpecDegreeN6 x q).trans hd) ?_
  intro j _
  exact (threeGridSpecBoundN6 τ x q hx j).trans
    (threeGridCoeffN6 (B := B) (τ.comp (algebraMap K F)) q hd hq)
#print axioms threeGridSpecBudgetN6
end Q484.ChartPhysical

