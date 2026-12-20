import Q484.HeightFull.ChosenWindowPsiLabels
import Q484.FourierCut.Polynomial
namespace Q484.JointCrystal
open Q484.Signed.Direct Q484.Height.MarkedProjection Q484.FourierCut MvPolynomial
noncomputable section
set_option maxHeartbeats 1500000
variable {I F : Type} [Field F] {J : I ⊕ (Bool × Fin 2) → Type}

def pureRawValues (V : Values (F:=F) J) : Values (F:=F) (J ∘ (psiAxisEquiv I).symm) :=
  ⟨V.X, V.B ∘ (psiAxisEquiv I).symm, V.W ∘ (psiAxisEquiv I).symm,
    V.W' ∘ (psiAxisEquiv I).symm, fun i => V.U ((psiAxisEquiv I).symm i),
    fun i => V.Y ((psiAxisEquiv I).symm i)⟩

theorem pureRawValues_affine (V : Values (F:=ℂ) J) :
    affine V ∘ (psiPReindex J).symm = affine (pureRawValues V) := by
  funext j
  rcases j with ⟨_, _ | (_ | (⟨i,r⟩ | ⟨⟨i,j⟩,r⟩))⟩ <;> rfl

theorem pureRawConjugate {d : ℕ} (σ : F →+* ℂ) (q : MvPolynomial (Unit × P J) F)
    (z : (Fin d → ℂ) → Unit × P J → ℂ) :
    conjugatePolynomial σ (rename (psiPReindex J) q) (fun p => z p ∘ (psiPReindex J).symm) =
      conjugatePolynomial σ q z := by
  funext p
  unfold conjugatePolynomial
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a j ha => simp only [map_mul,rename_X,map_X,eval_X,ha,Function.comp_apply,Equiv.symm_apply_apply]

#print axioms pureRawValues_affine
#print axioms pureRawConjugate
end
end Q484.JointCrystal
