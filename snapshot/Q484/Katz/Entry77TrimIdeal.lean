import Q484.HeightFull.ChosenIdealJoint

namespace Q484.HeightGrid
open Q484.Smooth Q484.Local Q484.Mixed NumberField MvPolynomial
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor

theorem entry77TrimIdeal {F V W S Y : Type} [Field F] [NumberField F]
    (repl : W → S → Matrix Y Y (MvPolynomial V F)) {H : ℝ}
    (env : jointEnvelope (fun z => ∃ v u i j m, (repl v u i j).coeff m = z) H) :
    ∃ E : Ideal (𝓞 F), E ≠ ⊥ ∧ normalizedLogNorm E ≤ H ∧
      ∀ v u i j, gridIdealClear E (repl v u i j) := by
  obtain ⟨E,he,hn,clear⟩ := jointEnvelope.ideal env
  exact ⟨E,he,hn,fun v u i j m => clear _ ⟨v,u,i,j,m,rfl⟩⟩

#print axioms entry77TrimIdeal
end Q484.HeightGrid
