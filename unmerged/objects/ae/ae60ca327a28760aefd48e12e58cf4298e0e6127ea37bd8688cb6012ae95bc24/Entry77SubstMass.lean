import Q484.Katz.Entry77Subst
import Q484.HeightComplex.GridNodeMass

namespace Q484.Katz
open Q484.HeightGrid Q484.Signed.Direct Q484.Smooth MvPolynomial
open scoped Classical
variable {F : Type} [Field F] [CharZero F] (τ : F →ₐ[ℚ] ℂ) (e : Fin 5 ↪ Entry77V)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 350000

theorem entry77SubstVarsMass (i : Entry77V) :
    nodeMass τ 1 (entry77SubstVars e i) ≤ 32 := by
  let U := fun i => !![(1 : MvPolynomial Entry77V F), X (e i); 0, 1]
  let L := fun i => !![(1 : MvPolynomial Entry77V F), 0; X (e i), 1]
  have hx (i : Fin 5) : nodeMass τ 1 (X (e i)) ≤ 1 := by
    rw [gridNodeSimplex,MvPolynomial.map_X]
    exact simplexMass_X _
  have hu (t : Fin 5) (a b : Fin 2) : nodeMass τ 1 (U t a b) ≤ 1 := by
    fin_cases a <;> fin_cases b <;> simp [U] <;> first | (solve | simp [nodeMass]) | exact hx t
  have hl (t : Fin 5) (a b : Fin 2) : nodeMass τ 1 (L t a b) ≤ 1 := by
    fin_cases a <;> fin_cases b <;> simp [L] <;> first | (solve | simp [nodeMass]) | exact hx t
  have hm (P Q : Matrix (Fin 2) (Fin 2) (MvPolynomial Entry77V F)) (B : ℝ)
      (hp : ∀ a b, nodeMass τ 1 (P a b) ≤ B) (hq : ∀ a b, nodeMass τ 1 (Q a b) ≤ 1)
      (a b : Fin 2) : nodeMass τ 1 ((P*Q) a b) ≤ B+B := by
    refine (gridNodeMatrix τ P Q a b (fun x => hq x b)).trans ?_
    rw [mul_one, Fin.sum_univ_two]
    exact add_le_add (hp _ _) (hp _ _)
  have h₂ := hm (U 0) (L 1) 1 (hu 0) (hl 1)
  have h₃ := hm (U 0 * L 1) (U 2) (1+1) h₂ (hu 2)
  have h₄ := hm (U 0 * L 1 * U 2) (L 3) ((1+1)+(1+1)) h₃ (hl 3)
  rcases i with (⟨a,b⟩|i)|i
  · change nodeMass τ 1 ((U 0 * L 1 * U 2 * L 3 * U 4) a b) ≤ 32
    exact (hm (U 0 * L 1 * U 2 * L 3) (U 4) _ h₄ (hu 4) a b).trans (by norm_num)
  · simp [entry77SubstVars,entry77SubstVars.entry77PtRing,nodeMass]
  · simp [entry77SubstVars,entry77SubstVars.entry77PtRing,nodeMass]

theorem entry77SubstMass (p : MvPolynomial Entry77V F) {D : ℕ} (hd : p.totalDegree ≤ D) :
    nodeMass τ 1 (entry77Subst e p) ≤ 32^D * nodeMass τ 1 p := by
  refine le_trans (b := nodeMass τ 32 p) ?_ ?_
  · conv_lhs => rw [p.as_sum,map_sum,gridNodeSimplex,map_sum]
    refine (simplexMass_sum _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [← gridNodeSimplex]
    change nodeMass τ 1 (eval₂ C (entry77SubstVars e) (monomial d (p.coeff d))) ≤ _
    rw [eval₂_monomial]
    refine (gridNodeMul τ _ _).trans (mul_le_mul (gridNodeConst τ _) ?_ (nodeMass_pos₀ ..) (norm_nonneg _))
    rw [gridNodeSimplex, Finsupp.prod, map_prod]
    refine (simplexMass_prod _ _).trans (Finset.prod_le_prod₀ (fun _ _ => simplexMass_nonneg _) ?_)
    intro i _
    rw [map_pow]
    refine (simplexMass_pow _ _).trans (pow_le_pow_left₀ (simplexMass_nonneg _) ?_ _)
    rw [← gridNodeSimplex]
    simpa using entry77SubstVarsMass τ e i
  · rw [mul_comm]
    simpa using nodeMass_scale τ 32 (by decide) p hd

theorem entry77SubstRow {Y : Type} [Fintype Y] (p : Y → MvPolynomial Entry77V F)
    {D : ℕ} {B : ℝ} (hd : ∀ j, (p j).totalDegree ≤ D) (hb : ∑ j, nodeMass τ 1 (p j) ≤ B) :
    ∑ j, nodeMass τ 1 (entry77Subst e (p j)) ≤ 32^D * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 32^D))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => entry77SubstMass τ e (p j) (hd j)

#print axioms entry77SubstRow
end Q484.Katz
