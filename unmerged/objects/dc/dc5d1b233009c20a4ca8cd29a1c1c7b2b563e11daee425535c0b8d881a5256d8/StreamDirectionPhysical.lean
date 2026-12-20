import Q484.SingleCrystal.StreamDirectionGridSmall
import Q484.SingleCrystal.StreamDirectionCanonicalFixed
namespace Q484.CompareFull
open Q484.JointCrystal Q484.CrystalFull Q484.Readout Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open scoped Classical NumberField
variable {K S I J : Type} [Field K] [NumberField K] {d D : ℕ}
    [Fintype S] [DecidableEq S] (h : Fin d ≃ Letter S)
    (lift : S × Fin 5 ↪ MarkParam I J) (r : ℕ)
    (p : MvPolynomial (Empty ⊕ Slots S) ℚ) (a : ManyNode S D)
theorem streamDirectionPhysical {L : ℕ} (hL : L ≤ D+1)
    (x : MarkParam I J → Fin L) (ψ : K →+* ℂ) (U : Frame ℂ) :
    let y := streamDirectionSmallNode lift hL x
    tensorCLM (2*r) (manyPeriodBlock S U * manyJetBlock (manyNodeMatrix ℂ y))
      (fun w => ψ (eval (fun j => gridNode K (x j))
        ((streamDirectionGrid h lift r p a K).coeff (h.symm ∘ w)))) =
      manyPhysicalJet r U (manyGridValue p) a y := by
  intro y
  unfold manyPhysicalJet
  congr 1
  funext w
  simpa only [← Function.comp_assoc,Equiv.self_comp_symm,Function.id_comp] using
    congrFun (streamDirectionGrid_small h lift r p a hL x ψ) (h.symm ∘ w)

#print axioms streamDirectionPhysical
end Q484.CompareFull
