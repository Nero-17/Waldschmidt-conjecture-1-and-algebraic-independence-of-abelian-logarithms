import Q484.SignedFull.DirectFinalJetEnvelope
import Q484.SignedFull.DirectFinalJetMarkedAffine
namespace Q484.Signed.Direct
open Q484.Crystal Q484.Local Q484.HeightGrid Q484.Smooth NumberField MvPolynomial
set_option maxHeartbeats 800000
variable {ι I J S F : Type} [Field F] [DecidableEq (Col I J)] {n : ℕ}
    (curve : I → S) (u : S) (n₀ : ℕ) (row col : J → I)
    (χ q : I → MvPolynomial (FinalParam I J S) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J) (c : ι → F)

theorem finalJetField_ignore_center :
    finalJetField curve u n₀ row col χ q label e c =
      finalJetField curve u n₀ row col 0 0 label e c := by
  funext j x
  rcases x with ⟨i,b⟩ | x
  · have h (a : Fin 2) :
        finalJetMatrix F curve u n₀ row col χ q (finalEllipticRow (label i) a) (e j) =
        finalJetMatrix F curve u n₀ row col 0 0 (finalEllipticRow (label i) a) (e j) := by
      cases label i <;> rfl
    simp only [finalJetField,h]
  · rfl

variable [NumberField F]
theorem finalJetField_uniform_envelope {B : ℝ} {d : ℕ} (hd : d ≠ 0) (hb : 0 ≤ B)
    (hc : ∀ i, IdealClears (Ideal.span {(d : 𝓞 F)}) (c i))
    (hc' : ∀ (σ : F →ₐ[ℚ] ℂ) i, ‖σ (c i)‖ ≤ B) :
    jointEnvelope (K := F) (fun z => ∃ j x m,
      (finalJetField curve u n₀ row col χ q label e c j x).coeff m = z)
      (Real.log d + Real.log (max 1 ((6+B)*(2*(1+(n₀:ℝ)))))) := by
  rw [finalJetField_ignore_center]
  simpa only [add_zero] using
    finalJetField_envelope curve u n₀ row col 0 0 label e c hd (le_refl (0:ℝ)) hb
      (fun _ => gridIdealClear.zero _) (fun _ => gridIdealClear.zero _)
      (by intros; simp [nodeMass]) (by intros; simp [nodeMass]) hc hc'

theorem finalJetMarkedField_envelope (s : I → F) {B : ℝ} {d : ℕ} (hd : d ≠ 0) (hb : 0 ≤ B)
    (hc : ∀ i, IdealClears (Ideal.span {(d : 𝓞 F)}) (c i))
    (hc' : ∀ (σ : F →ₐ[ℚ] ℂ) i, ‖σ (c i)‖ ≤ B) :
    jointEnvelope (K := F) (fun z => ∃ j x m,
      (finalJetField curve u n₀ row col (finalJetMarkedChi s) (finalJetMarkedQ F) label e c j x).coeff m = z)
      (Real.log d + Real.log (max 1 ((6+B)*(2*(1+(n₀:ℝ)))))) :=
  finalJetField_uniform_envelope curve u n₀ row col _ _ label e c hd hb hc hc'

#print axioms finalJetMarkedField_envelope
end Q484.Signed.Direct
