import Q484.Katz.Entry77MarkParam
import Q484.Crystal.Unipotent
namespace Q484.Katz
open MvPolynomial Q484.Crystal Q484.HeightGrid
noncomputable section
abbrev Entry77V := MarkParam (Fin 2) Empty
variable {F K : Type} [Field F] [Field K]
def entry77SubstVars (e : Fin 5 ↪ Entry77V) : Entry77V → MvPolynomial Entry77V F :=
  let U := fun i => !![(1 : MvPolynomial Entry77V F), X (e i); 0, 1]
  let L := fun i => !![(1 : MvPolynomial Entry77V F), 0; X (e i), 1]
  entry77PtRing (U 0 * L 1 * U 2 * L 3 * U 4)
where
  entry77PtRing (A : Matrix (Fin 2) (Fin 2) (MvPolynomial Entry77V F)) : Entry77V → MvPolynomial Entry77V F
  | .inl (.inl ij) => A ij.1 ij.2
  | _ => 0

def entry77Subst (e : Fin 5 ↪ Entry77V) : MvPolynomial Entry77V F →+* MvPolynomial Entry77V F :=
  eval₂Hom C (entry77SubstVars e)

set_option maxHeartbeats 1200000 in
theorem entry77Subst_eval (e : Fin 5 ↪ Entry77V) (σ : F →+* K) (z : Entry77V → K)
    (p : MvPolynomial Entry77V F) :
    eval z (MvPolynomial.map σ (entry77Subst e p)) =
    eval (entry77Pt (fiveShears (z ∘ e))) (MvPolynomial.map σ p) := by
  have h : ((eval z).comp (MvPolynomial.map σ)).comp (entry77Subst e) =
      (eval (entry77Pt (fiveShears (z ∘ e)))).comp (MvPolynomial.map σ) := by
    ext i
    · simp [entry77Subst]
    · rcases i with (⟨a,b⟩|j)|k
      · fin_cases a <;> fin_cases b <;>
          simp [entry77Subst, entry77SubstVars,entry77SubstVars.entry77PtRing,
            entry77Pt,fiveShears,upperShear,lowerShear,Matrix.mul_apply,Fin.sum_univ_two]
      · exact Empty.elim j
      · simp [entry77Subst,entry77SubstVars,entry77SubstVars.entry77PtRing,entry77Pt]
  exact DFunLike.congr_fun h p

theorem entry77Subst_true (e : Fin 5 ↪ Entry77V) (σ : F →+* K)
    (B : Matrix (Fin 2) (Fin 2) K) (hb : B.det = 1) :
    ∃ z : Entry77V → K, ∀ p : MvPolynomial Entry77V F,
      eval z (MvPolynomial.map σ (entry77Subst e p)) =
      eval (entry77Pt B) (MvPolynomial.map σ p) := by
  obtain ⟨a,ha⟩ := fiveShears_surj B hb
  refine ⟨Function.extend e a 0,fun p => ?_⟩
  have he : (Function.extend e a (0 : Entry77V → K)) ∘ e = a := by
    funext i
    exact e.injective.extend_apply a 0 i
  rw [entry77Subst_eval,he,ha]
#print axioms entry77Subst_true
end
end Q484.Katz
