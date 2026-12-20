import Q484.HeightFull.ChosenSymbolicJet
import Q484.SignedFull.DirectFinalJetWordMass

namespace Q484.HeightGrid
open Q484.Mixed Q484.Readout Q484.PositiveSection Q484.Crystal MvPolynomial Q484.Smooth
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {F A V : Type} [Field F] [Fintype A] {d : ℕ}
    (Z : Fin d → Fin d → MvPolynomial V F) (W : Fin d → A → MvPolynomial A F)

def manyPairField (i : Fin d) (j : A) : MvPolynomial A (MvPolynomial V F) :=
  ∑ t, C (Z t i) * MvPolynomial.map C (W t j)

def manyPairFieldJet (q : MvPolynomial A F) (x : A → F) (k : Fin d → ℕ) :=
  chosenSymbolicJet (manyPairField Z W) (MvPolynomial.map C q) (C ∘ x) k

private theorem manyPairLiftPartial {V : Type} (j : A) (p : MvPolynomial A F) :
    pderiv j (MvPolynomial.map (C : F →+* MvPolynomial V F) p) =
      MvPolynomial.map C (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | mul_X p i h =>
    by_cases hi : i = j
    · subst i
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul,
        MvPolynomial.map_X, pderiv_X_self, map_one, h]
    · simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul,
        MvPolynomial.map_X, pderiv_X_of_ne hi, map_zero, h]

private def manyPairWordLinear {V : Type} (M : Fin d → A → MvPolynomial A (MvPolynomial V F))
    {n : ℕ} (a : Fin n → Fin d) :
    MvPolynomial A (MvPolynomial V F) →ₗ[MvPolynomial V F] MvPolynomial A (MvPolynomial V F) where
  toFun p := wordDeriv (fun i p => ∑ j, M i j * pderiv j p) a p
  map_add' p q := by
    induction n generalizing p q with
    | zero => rfl
    | succ n ih =>
      simp only [wordDeriv, map_add, mul_add, Finset.sum_add_distrib]
      exact ih _ _ _
  map_smul' s p := by
    simp only [RingHom.id_apply]
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      rw [wordDeriv, wordDeriv, ← ih]
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_smul_comm]
      congr 1
      exact (pderiv j).toLinearMap.map_smul s p

theorem manyPairWordExpand {n : ℕ} (a : Fin n → Fin d) (q : MvPolynomial A F) :
    wordDeriv (fun i p => ∑ j, manyPairField Z W i j * pderiv j p) a
      (MvPolynomial.map C q) =
    ∑ b : Fin n → Fin d, C (∏ i, Z (b i) (a i)) *
      MvPolynomial.map C (wordDeriv (fun i p => ∑ j, W i j * pderiv j p) b q) := by
  induction n generalizing q with
  | zero => simp [wordDeriv, Fintype.sum_unique]
  | succ n ih =>
    let D := fun i (p : MvPolynomial A F) => ∑ j, W i j * pderiv j p
    let M := manyPairField Z W
    let B := fun t => Z t (a 0)
    have hs : (∑ j, M (a 0) j * pderiv j (MvPolynomial.map C q)) =
        ∑ t, B t • MvPolynomial.map (C : F →+* MvPolynomial V F) (D t q) := by
      simp only [M, manyPairField, manyPairLiftPartial, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [MvPolynomial.smul_eq_C_mul, D, B, map_sum, map_mul, Finset.mul_sum, mul_assoc]
    rw [wordDeriv, hs]
    let f := manyPairWordLinear M (Fin.tail a)
    change f _ = _
    rw [map_sum]
    conv_rhs => rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin d)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul]
    have hh : f (MvPolynomial.map (C : F →+* MvPolynomial V F) (D t q)) = _ := ih (Fin.tail a) (D t q)
    rw [hh, MvPolynomial.smul_eq_C_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ, D, B, Fin.tail, mul_assoc]

theorem manyPairFieldJet_expand (q : MvPolynomial A F) (x : A → F) (k : Fin d → ℕ) :
    manyPairFieldJet Z W q x k =
      wordCoefficient (fun a : Fin (∑ i,k i) → Fin d =>
        ∑ b : Fin (∑ i,k i) → Fin d,
          (∏ i, Z (b i) (a i)) *
          C ((((∑ i,k i).factorial : F)⁻¹) *
            eval x (wordDeriv (fun i p => ∑ j, W i j * pderiv j p) b q))) k := by
  have hm (p : MvPolynomial A F) :
      eval ((C : F →+* MvPolynomial V F) ∘ x) (MvPolynomial.map C p) =
        C (eval x p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | mul_X p i h => simp only [map_mul, MvPolynomial.map_X, eval_X, h, Function.comp_apply]
  unfold manyPairFieldJet chosenSymbolicJet
  congr 1
  funext a
  rw [manyPairWordExpand, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, eval_C, hm, map_mul, mul_left_comm]

theorem manyPairFieldJet_degree (q : MvPolynomial A F) (x : A → F) (k : Fin d → ℕ)
    {D : ℕ} (h : ∀ i j, (Z i j).totalDegree ≤ D) :
    (manyPairFieldJet Z W q x k).totalDegree ≤ (∑ i,k i)*D := by
  rw [manyPairFieldJet_expand, wordCoefficient]
  apply totalDegree_finsetSum_le
  intro a _
  split
  · apply totalDegree_finsetSum_le
    intro b _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, add_zero]
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => h _ _).trans ?_)
    simp
  · simp

theorem manyPairFieldJet_mass (q : MvPolynomial A F) (x : A → F) (k : Fin d → ℕ)
    (σ : F →+* ℂ) {B H : ℝ} (hB : 0 ≤ B) (hH : 0 ≤ H)
    (h : ∀ i j, simplexMass (MvPolynomial.map σ (Z i j)) ≤ B)
    (hw : ∀ b : Fin (∑ i,k i) → Fin d, ‖σ ((((∑ i,k i).factorial : F)⁻¹) *
        eval x (wordDeriv (fun i p => ∑ j, W i j * pderiv j p) b q))‖ ≤ H) :
    simplexMass (MvPolynomial.map σ (manyPairFieldJet Z W q x k)) ≤
      ((d:ℝ)*(d*B))^(∑ i,k i) * H := by
  rw [manyPairFieldJet_expand, wordCoefficient, map_sum]
  refine (simplexMass_sum _ _).trans ((Finset.sum_le_sum
    (g := fun _ => ((d:ℝ)*B)^(∑ i,k i)*H) ?_).trans ?_)
  · intro a _
    split
    · rw [map_sum]
      refine (simplexMass_sum _ _).trans ((Finset.sum_le_sum
        (g := fun _ => B^(∑ i,k i)*H) ?_).trans ?_)
      · intro b _
        rw [map_mul, map_prod, map_C]
        refine (simplexMass_mul _ _).trans (mul_le_mul ?_ ((simplexMass_C _).trans (hw b))
          (simplexMass_nonneg _) (by positivity))
        refine (simplexMass_prod _ _).trans ((Finset.prod_le_prod₀
          (fun _ _ => simplexMass_nonneg _) (fun _ _ => h _ _)).trans ?_)
        simp
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, mul_pow, mul_assoc, le_refl]
    · simp [simplexMass]; positivity
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, mul_pow, mul_assoc, le_refl]

#print axioms manyPairFieldJet_expand
#print axioms manyPairFieldJet_degree
#print axioms manyPairFieldJet_mass
end
end Q484.HeightGrid

