import Q484.Crystal.ExceptionNeroPeterUnits

namespace Q484.Crystal
open MvPolynomial
noncomputable section

variable {I Γ : Type} [Fintype I]

def neroCoordinates (M : I → NeroSL ℂ) (k : I × Fin 2 × Fin 2) : ℂ :=
  (M k.1).val k.2.1 k.2.2

def neroPeterPolynomial (i : I) (d r s : ℕ) : MvPolynomial (I × Fin 2 × Fin 2) ℂ :=
  fourPeterEntry (Matrix.of fun j k => X (i,j,k)) d r s

theorem neroPeterPolynomial_eval (M : I → NeroSL ℂ) (i : I) (d r s : ℕ) :
    eval (neroCoordinates M) (neroPeterPolynomial i d r s) =
      fourPeterEntry (M i).val d r s := by
  unfold neroPeterPolynomial
  rw [fourPeterMap]
  suffices he : (Matrix.of (fun j k : Fin 2 => (X (i,j,k) :
      MvPolynomial (I × Fin 2 × Fin 2) ℂ))).map (eval (neroCoordinates M)) = (M i).val by
    rw [he]
  ext j k
  simp [neroCoordinates]

set_option maxHeartbeats 650000 in
theorem neroPeterRelation [DecidableEq I] (n : I → ℕ) (c : (∀ i, NeroPeterIndex (n i)) → ℂ) :
    ∃ P : MvPolynomial (I × Fin 2 × Fin 2) ℂ, ∀ M : I → NeroSL ℂ,
      eval (neroCoordinates M) P =
        ∑ b : ∀ i, NeroPeterIndex (n i), c b *
          ∏ i, fourPeterEntry (M i).val (b i).1.val (b i).2.1.val (b i).2.2.val := by
  classical
  let P : MvPolynomial (I × Fin 2 × Fin 2) ℂ :=
    ∑ b : ∀ i, NeroPeterIndex (n i), C (c b) *
      ∏ i, neroPeterPolynomial i (b i).1.val (b i).2.1.val (b i).2.2.val
  have he (M : I → NeroSL ℂ) : eval (neroCoordinates M) P =
      ∑ b : ∀ i, NeroPeterIndex (n i), c b *
        ∏ i, fourPeterEntry (M i).val (b i).1.val (b i).2.1.val (b i).2.2.val := by
    simp only [P, map_sum, map_mul, map_prod, eval_C, neroPeterPolynomial_eval]
  exact ⟨P,he⟩

set_option maxHeartbeats 650000 in
theorem exceptionNeroDense (n : I → ℕ) (ρ : Γ → I → NeroSL ℂ)
    (dense : ∀ P : MvPolynomial (I × Fin 2 × Fin 2) ℂ,
      (∀ g, eval (neroCoordinates (ρ g)) P = 0) →
        ∀ M : I → NeroSL ℂ, eval (neroCoordinates M) P = 0) :
    LinearIndependent ℂ (fun a : ∀ i, NeroPeterIndex (n i) =>
      fun g : Γ => ∏ i, fourPeterEntry (ρ g i).val (a i).1.val (a i).2.1.val (a i).2.2.val) := by
  classical
  let nodes : ∀ i, Fin (n i+1) ↪ ℂ := fun i =>
    ⟨fun j => (j.val : ℂ), fun a b h => Fin.ext (Nat.cast_injective h)⟩
  have hb (i : I) (d : ℕ) (_ : d ≤ n i) (j : Fin (d+1)) : (d.choose j.val : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ j.isLt)).ne'
  apply Fintype.linearIndependent_iff.mpr
  intro c hc a
  obtain ⟨P,he⟩ := neroPeterRelation n c
  have hz : ∀ g, eval (neroCoordinates (ρ g)) P = 0 := by
    intro g
    rw [he]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc g
  refine Fintype.linearIndependent_iff.mp (exceptionNeroPeterProduct n nodes hb) c ?_ a
  funext M
  simpa only [he, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using dense P hz M

#print axioms exceptionNeroDense
end
end Q484.Crystal


