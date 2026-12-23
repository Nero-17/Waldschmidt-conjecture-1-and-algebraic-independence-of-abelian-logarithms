import Q484.Tensor.AssignedDigits
import Q484.Spectral.AssignedPolynomial

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Polynomial
open scoped Matrix.Norms.Operator
noncomputable section

variable {s A ρ : ℕ} {I H : Type} [DecidableEq I] [Fintype I] [Fintype H]

private theorem shiftMain29 (f : GaussianInt[X]) (b : ℕ) :
    gaussianMass (f * X^b) ≤ gaussianMass f ∧
    gaussianEval gaussianPlus (b+b) 2 (f * X^b) = gaussianEval gaussianPlus b 2 f := by
  have hm : gaussianMass (X^b) ≤ 1 := by
    simpa using gaussianMass_term 1 b
  constructor
  · exact (gaussianMass_mul _ _).trans
      (mul_le_of_le_one_right (gaussianMass_nonneg _) hm)
  · have hx : eval₂RingHom gaussianPlus (2:ℂ) (X^b) = (2:ℂ)^b :=
      eval₂_X_pow _ _
    simp only [gaussianEval,map_mul,hx,zpow_neg,zpow_natCast,pow_add]
    field_simp

private theorem fixedDigitNorm29 {J : Type} [Fintype J] (U V : Matrix J J ℂ)
    (r B : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ B)
    (hu : ∀ i j, ‖U i j‖ ≤ B) (he : ∀ i j, ‖U i j - V i j‖ ≤ r) :
    ‖U‖ ≤ Fintype.card J * (B+r) ∧ ‖V‖ ≤ Fintype.card J * (B+r) := by
  have h : ‖U‖ ≤ Fintype.card J * B := by
    simpa using entry_op_error U 0 B hb (by simpa using hu)
  constructor
  · exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr) (by positivity))
  · rw [mul_add]
    have ht := norm_add_le U (V - U)
    rw [add_sub_cancel, norm_sub_rev] at ht
    exact ht.trans (add_le_add h (entry_op_error U V r hr he))

set_option maxHeartbeats 4200000 in
theorem u29_fixed_digit_stations (c : Fin s → Fin 2 → Fin A → Matrix H H ℂ)
    (P : Fin s → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) ℂ)
    (Q : Fin s → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) ℂ)
    (b k : ℕ) (hc : ∀ i j a u v, ‖c i j a u v‖ ≤ 2^k)
    (hp : ∀ i j u v, ‖P i j u v‖ ≤ 2^k) (hq : ∀ i j u v, ‖Q i j u v‖ ≤ 2^k)
    (F : ℂ → GaussianInt[X])
    (hF : ∀ z : ℂ, ‖z‖ ≤ 2^k →
      (F z).natDegree ≤ b+k+1 ∧ gaussianMass (F z) ≤ 2*((b+k+1:ℕ):ℝ) ∧
      ‖z - gaussianEval gaussianPlus b 2 (F z)‖ ≤ 1/2^b) :
    let c' := fun i j a => (c i j a).map (fun z => F z * X^b)
    let P' := fun i j => (P i j).map F
    let Q' := fun i j => (Q i j).map F
    (∀ i j a, entryDegreeLE (c' i j a) (2*b+k+1)) ∧
    (∀ i j, entryDegreeLE (P' i j) (b+k+1)) ∧
    (∀ i j, entryDegreeLE (Q' i j) (b+k+1)) ∧
    (∀ i j a u v, gaussianMass (c' i j a u v) ≤ 2*((b+k+1:ℕ):ℝ)) ∧
    ∀ w n, n < s →
      let U := assignedComplex c P Q w n
      let S := assignedStation c' P' Q' w n
      let V := S.map (gaussianEval gaussianPlus (b+b) 2)
      let M := (Fintype.card (Fin A × (I × H)) : ℝ) *
        (2^k + ρ * ((2:ℝ)^k * 2^k) + assignedDigitError ρ b k)
      ‖U‖ ≤ M ∧ ‖V‖ ≤ M ∧
      (∀ u v, ‖U u v - V u v‖ ≤ assignedDigitError ρ b k) ∧
      entryDegreeLE S ((b+k+1)+(b+k+1)) ∧
      ∀ u v, gaussianMass (S u v) ≤ assignedDigitMass ρ b k := by
  intro c' P' Q'
  have dc (i j a u v) : (c' i j a u v).natDegree ≤ 2*b+k+1 := by
    change (F (c i j a u v) * X^b).natDegree ≤ _
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    have := (hF _ (hc i j a u v)).1
    omega
  have mc (i j a u v) : gaussianMass (c' i j a u v) ≤ 2*((b+k+1:ℕ):ℝ) :=
    (shiftMain29 (F (c i j a u v)) b).1.trans (hF _ (hc i j a u v)).2.1
  have dr (i j u v) : (P' i j u v).natDegree ≤ b+k+1 := (hF _ (hp i j u v)).1
  have dt (i j u v) : (Q' i j u v).natDegree ≤ b+k+1 := (hF _ (hq i j u v)).1
  refine ⟨dc,dr,dt,mc,?_⟩
  intro w n hn
  let i : Fin s := ⟨n, hn⟩
  simp only [assignedComplex, assignedStation, stationAtBit, dif_pos hn]
  have hc' : ∀ a u v, ‖c i (w i) a u v -
      gaussianEval gaussianPlus (b+b) 2 (c' i (w i) a u v)‖ ≤ 1/2^b := by
    intro a u v
    simp only [c',Matrix.map_apply,(shiftMain29 (F (c i (w i) a u v)) b).2]
    exact (hF _ (hc i (w i) a u v)).2.2
  have he := assignedPolynomial_round (c i (w i)) (P i (w i)) (Q i (w i))
    (c' i (w i)) (P' i (w i)) (Q' i (w i))
    b b (2^k) (1/2^b) (by positivity) (by positivity) (hp i (w i)) (hq i (w i))
    hc' (fun u v => (hF _ (hp i (w i) u v)).2.2)
      (fun u v => (hF _ (hq i (w i) u v)).2.2)
  have hnorm := fixedDigitNorm29 _ _ (assignedDigitError ρ b k)
    (2^k + ρ * ((2:ℝ)^k * 2^k)) (by unfold assignedDigitError; dsimp; positivity)
    (by positivity) (by
      intro u v
      rw [Matrix.add_apply]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · by_cases h : u.1 = v.1 <;> by_cases g : u.2.1 = v.2.1 <;>
          simp [assignedBlocks, repeatedInput, Matrix.kronecker, Matrix.kroneckerMap,
            Matrix.one_apply, h, g, hc, show (0:ℝ) ≤ 2^k by positivity]
      · rw [Matrix.mul_apply]
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _j : Fin ρ, (2:ℝ)^k * 2^k := by
            apply Finset.sum_le_sum
            intro j _
            rw [norm_mul]
            exact mul_le_mul (hp _ _ _ _) (hq _ _ _ _) (norm_nonneg _) (by positivity)
          _ = _ := by simp [nsmul_eq_mul]) he
  refine ⟨hnorm.1, hnorm.2, he, ?_, ?_⟩
  · exact assignedPolynomial_degree _ _ _ _ _
      (fun a u v => (dc i (w i) a u v).trans (by omega)) (dr i (w i)) (dt i (w i))
  · have hle : 2*((b+k+1:ℕ):ℝ) ≤ 2*((b+b+k+1:ℕ):ℝ) := by
      gcongr
      <;> omega
    exact assignedPolynomial_mass _ _ _ _ _ _ (by positivity)
      (fun a u v => (mc i (w i) a u v).trans hle)
      (fun u v => (hF _ (hp i (w i) u v)).2.1)
      (fun u v => (hF _ (hq i (w i) u v)).2.1)

#print axioms u29_fixed_digit_stations
end
end Q484.Unnumbered20
