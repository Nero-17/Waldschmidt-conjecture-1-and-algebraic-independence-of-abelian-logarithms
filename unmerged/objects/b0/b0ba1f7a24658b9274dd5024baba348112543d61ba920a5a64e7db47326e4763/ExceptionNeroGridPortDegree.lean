import Q484.Crystal.ExceptionNeroGridAction

namespace Q484.Crystal
open MvPolynomial
noncomputable section

variable {I : Type} [DecidableEq I] {n : ℕ}
local notation "P" => MvPolynomial (I × Fin 5) ℂ
local notation "M" => Matrix (Fin 2) (Fin 2) P

private def portUpper (i : I) (j : Fin 5) : M := !![1, X (i,j); 0, 1]
private def portLower (i : I) (j : Fin 5) : M := !![1, 0; X (i,j), 1]
private def portFive (i : I) : M :=
  portUpper i 0 * portLower i 1 * portUpper i 2 * portLower i 3 * portUpper i 4

omit [DecidableEq I] in
private theorem portEval (i : I) (z : I × Fin 5 → ℂ) (r s : Fin 2) :
    eval z (portFive i r s) = (neroGridShears z i).val r s := by
  have hu (j : Fin 5) : (portUpper i j).map (eval z) = upperShear (z (i,j)) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [portUpper,upperShear]
  have hl (j : Fin 5) : (portLower i j).map (eval z) = lowerShear (z (i,j)) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [portLower,lowerShear]
  change ((portFive i).map (eval z)) r s = _
  simp only [portFive,Matrix.map_mul,hu,hl,neroGridShears,fiveShears]

private theorem portDegree (i : I) (k : I × Fin 5) (r s : Fin 2) :
    (portFive i r s).degreeOf k ≤ if i = k.1 then 1 else 0 := by
  let D (A : M) (d : ℕ) := ∀ a b, (A a b).degreeOf k ≤ d
  have prod {A B : M} {d e : ℕ} (ha : D A d) (hb : D B e) : D (A * B) (d+e) := by
    intro a b
    rw [Matrix.mul_apply]
    apply (degreeOf_sum_le _ _ _).trans
    exact Finset.sup_le fun c _ => (degreeOf_mul_le _ _ _).trans (Nat.add_le_add (ha a c) (hb c b))
  let weight (j : Fin 5) := if k = (i,j) then 1 else 0
  have hu (j : Fin 5) : D (portUpper i j) (weight j) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [portUpper,degreeOf_X,weight]
  have hl (j : Fin 5) : D (portLower i j) (weight j) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [portLower,degreeOf_X,weight]
  apply (prod (prod (prod (prod (hu 0) (hl 1)) (hu 2)) (hl 3)) (hu 4) r s).trans
  rcases k with ⟨t,j⟩
  by_cases h : i = t
  · subst t
    fin_cases j <;> simp [weight]
  · simp [weight,h,Ne.symm h]

theorem exceptionNeroGridPortDegree (port : Fin n → I)
    (φ : ((Fin n → Fin 2) → ℂ) →ₗ[ℂ] ℂ) (x : (Fin n → Fin 2) → ℂ) :
    ∃ p : P, (∀ k, p.degreeOf k ≤ (Finset.univ.filter (fun j => port j = k.1)).card) ∧
      ∀ z, eval z p = φ (neroGridAction port (neroGridShears z) x) := by
  classical
  let entry (r s : Fin n → Fin 2) : P := ∏ j, portFive (port j) (r j) (s j)
  refine ⟨∑ r, (∑ s, entry r s * C (x s)) * C (φ (Pi.single r 1)), ?_, ?_⟩
  · intro k
    apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro r _
    apply (degreeOf_mul_le _ _ _).trans
    rw [degreeOf_C,Nat.add_zero]
    apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro s _
    apply (degreeOf_mul_le _ _ _).trans
    rw [degreeOf_C,Nat.add_zero]
    unfold entry
    apply (degreeOf_prod_le _ _ _).trans
    simpa only [Finset.sum_boole,Nat.cast_id] using
      (Finset.sum_le_sum (s := Finset.univ) fun j _ => portDegree (port j) k (r j) (s j))
  intro z
  have expansion (w : (Fin n → Fin 2) → ℂ) :
      φ w = ∑ r, w r * φ (Pi.single r 1) := by
    have hu : (∑ r, w r • (Pi.single r 1 : (Fin n → Fin 2) → ℂ)) = w := by
      ext r
      simp [Finset.sum_apply, Pi.single_apply]
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg φ hu.symm
  change _ = φ ((neroGridMatrix port (neroGridShears z)).mulVec x)
  rw [expansion]
  simp only [map_sum,map_mul,eval_C,entry,map_prod,portEval,Matrix.mulVec,dotProduct,
    neroGridMatrix_apply]

#print axioms exceptionNeroGridPortDegree
end
end Q484.Crystal

