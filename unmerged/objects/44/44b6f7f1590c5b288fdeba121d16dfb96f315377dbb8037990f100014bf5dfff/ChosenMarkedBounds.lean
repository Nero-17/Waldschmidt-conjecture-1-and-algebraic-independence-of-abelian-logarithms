import Q484.HeightFull.ChosenWordExpand

namespace Q484.HeightGrid
open Q484.Mixed Q484.Readout Q484.PositiveSection Q484.Crystal MvPolynomial Q484.Smooth
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {F A I J : Type} [Field F] [Fintype A] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I)
    (W : Col I J → A → MvPolynomial A F)


theorem chosenMarkedJet_expand (q : MvPolynomial A F) (x : A → F) (k : Fin d → ℕ) :
    chosenMarkedJet e row col W q x k =
      wordCoefficient (fun a : Fin (∑ i,k i) → Fin d =>
        ∑ b : Fin (∑ i,k i) → Fin d,
          (∏ i, chosenTransportMatrix row col F (e (b i)) (e (a i))) *
          C ((((∑ i,k i).factorial : F)⁻¹) *
            eval x (wordDeriv (fun i p => ∑ j, W (e i) j * pderiv j p) b q))) k := by
  have hm (p : MvPolynomial A F) :
      eval ((C : F →+* MvPolynomial (MarkParam I J) F) ∘ x) (MvPolynomial.map C p) =
        C (eval x p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | mul_X p i h => simp only [map_mul, MvPolynomial.map_X, eval_X, h, Function.comp_apply]
  unfold chosenMarkedJet chosenSymbolicJet
  congr 1
  funext a
  rw [chosenWordExpand, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, eval_C, hm, map_mul, mul_left_comm]

theorem chosenMarkedJet_degree (q : MvPolynomial A F) (x : A → F) (k : Fin d → ℕ)
    {D : ℕ} (h : ∀ i j, (chosenTransportMatrix row col F i j).totalDegree ≤ D) :
    (chosenMarkedJet e row col W q x k).totalDegree ≤ (∑ i,k i)*D := by
  rw [chosenMarkedJet_expand, wordCoefficient]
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

theorem chosenMarkedJet_mass (q : MvPolynomial A F) (x : A → F) (k : Fin d → ℕ)
    (σ : F →+* ℂ) {B H : ℝ} (hB : 0 ≤ B) (hH : 0 ≤ H)
    (h : ∀ i j, simplexMass (MvPolynomial.map σ (chosenTransportMatrix row col F i j)) ≤ B)
    (hw : ∀ b : Fin (∑ i,k i) → Fin d, ‖σ ((((∑ i,k i).factorial : F)⁻¹) *
        eval x (wordDeriv (fun i p => ∑ j, W (e i) j * pderiv j p) b q))‖ ≤ H) :
    simplexMass (MvPolynomial.map σ (chosenMarkedJet e row col W q x k)) ≤
      ((d:ℝ)*(d*B))^(∑ i,k i) * H := by
  rw [chosenMarkedJet_expand, wordCoefficient, map_sum]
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

#print axioms chosenMarkedJet_expand
#print axioms chosenMarkedJet_degree
#print axioms chosenMarkedJet_mass
end
end Q484.HeightGrid
