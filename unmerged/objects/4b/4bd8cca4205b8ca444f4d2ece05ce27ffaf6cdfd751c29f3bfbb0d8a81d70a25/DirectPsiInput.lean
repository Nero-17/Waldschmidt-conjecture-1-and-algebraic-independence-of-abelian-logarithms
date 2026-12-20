import Q484.SignedFull.DirectPsiCutEval
import Q484.SignedFull.DirectFinalJetPsiEval
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial
noncomputable section
variable {F K I J T : Type} [Field F] [CommRing K] [Fintype I] [Fintype J]
def psiChosenInput (V : (I ⊕ Fin 2) × Fin 3 → K) (x : K)
    (Z : J → Kˣ) (fixed : Fin 2 × Fin 3 → K) : ChosenGenerator I J → K :=
  Sum.elim (Sum.elim V (Sum.elim (fun _ => x)
    (fun p => if p.2 then (Z p.1 : K) else (↑(Z p.1)⁻¹ : K)))) fixed ∘ (psiSplitEquiv I J).symm

theorem directPsiCut_input (φ : F →+* K) (z : MarkParam I J → K)
    (V : (I ⊕ Fin 2) × Fin 3 → K) (x : K) (Z : J → Kˣ) (fixed : Fin 2 × Fin 3 → K)
    (terms : ℕ → Finset T) (q : ℕ → T → MvPolynomial (ChosenGenerator I J) F)
    (index : ∀ h, T → Fin h → MarkParam I J) (c : I → F) (cut : ℕ) :
    eval₂Hom (eval₂Hom φ z) (psiChosenInput V x Z fixed) (chosenPsiCut terms q index c cut) =
    ∑ h ∈ Finset.range (cut+1), ∑ t ∈ terms h, ∑ m ∈ (q h t).support,
      finalJetPsiEval φ (fun i => z (.inl i)) V x Z
        (directPsiPiece c (index h t) (q h t) m) *
      eval₂Hom φ fixed (psiFixedPoly F m) := by
  rw [directPsiCut_eval]
  simp only [psiChosenInput, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, finalJetPsiEval]
#print axioms directPsiCut_input
end
end Q484.Signed.Direct

