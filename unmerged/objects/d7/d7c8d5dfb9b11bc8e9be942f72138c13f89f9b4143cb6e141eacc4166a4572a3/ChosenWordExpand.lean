import Q484.HeightFull.ChosenSymbolicJet
import Q484.SignedFull.DirectFinalJetWordMass

namespace Q484.HeightGrid
open Q484.Mixed Q484.Readout Q484.PositiveSection Q484.Crystal MvPolynomial Q484.Smooth
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {F A I J : Type} [Field F] [Fintype A] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I)
    (W : Col I J → A → MvPolynomial A F)

private theorem chosenLiftPartial {V : Type} (j : A) (p : MvPolynomial A F) :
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

private def chosenWordLinear {V : Type} (M : Fin d → A → MvPolynomial A (MvPolynomial V F))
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

theorem chosenWordExpand {n : ℕ} (a : Fin n → Fin d) (q : MvPolynomial A F) :
    wordDeriv (fun i p => ∑ j, chosenMarkedField e row col W i j * pderiv j p) a
      (MvPolynomial.map C q) =
    ∑ b : Fin n → Fin d, C (∏ i, chosenTransportMatrix row col F (e (b i)) (e (a i))) *
      MvPolynomial.map C (wordDeriv (fun i p => ∑ j, W (e i) j * pderiv j p) b q) := by
  induction n generalizing q with
  | zero => simp [wordDeriv, Fintype.sum_unique]
  | succ n ih =>
    let D := fun i (p : MvPolynomial A F) => ∑ j, W (e i) j * pderiv j p
    let M := chosenMarkedField e row col W
    let B := fun t => chosenTransportMatrix row col F (e t) (e (a 0))
    have hs : (∑ j, M (a 0) j * pderiv j (MvPolynomial.map C q)) =
        ∑ t, B t • MvPolynomial.map (C : F →+* MvPolynomial (MarkParam I J) F) (D t q) := by
      simp only [M, chosenMarkedField, chosenLiftPartial, Finset.sum_mul]
      rw [Finset.sum_comm, ← e.sum_comp]
      simp only [MvPolynomial.smul_eq_C_mul, D, B, map_sum, map_mul, Finset.mul_sum, mul_assoc]
    rw [wordDeriv, hs]
    let f := chosenWordLinear M (Fin.tail a)
    change f _ = _
    rw [map_sum]
    conv_rhs => rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin d)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul]
    have hh : f (MvPolynomial.map (C : F →+* MvPolynomial (MarkParam I J) F) (D t q)) = _ := ih (Fin.tail a) (D t q)
    rw [hh, MvPolynomial.smul_eq_C_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ, D, B, Fin.tail, mul_assoc]

#print axioms chosenWordExpand
end
end Q484.HeightGrid
