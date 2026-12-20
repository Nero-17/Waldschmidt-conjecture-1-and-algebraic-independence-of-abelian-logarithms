import Q484.HeightGrid.SamplesMatrix
import Q484.HeightGrid.JetTransport
import Q484.HeightFull.ReceiveSignedSite

namespace Q484.HeightGrid.Direct
open Q484.Crystal Q484.Height Q484.Criterion Matrix MvPolynomial
variable {I J V S Y F : Type} (row col : J → I) (scale : ℕ)
    (idx : V → Option (MarkIndex I J)) {L : ℕ} (i : MarkParam I J → Fin L)

theorem siteLetters_chart [Field F] (op : S → Matrix Y Y (MvPolynomial V F)) :
    (fun z => ((op z).map (chartSubstitution row col scale idx)).map
      (eval (fun j => gridNode F (i j)))) =
      fun z => (op z).map (eval (fun j => (signedSite row col scale idx i j : F))) := by
  funext z
  ext l k : 1
  exact signedSite_eval row col scale idx i (op z l k)

variable [Fintype (Col I J)] [DecidableEq (Col I J)] [Fintype J] [DecidableEq J]

theorem inverse_signedSite (a : MarkIndex I J → ℤ)
    (hs : (scale : ℂ) ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.det ≠ 0)
    (pure : Fin 2 ⊕ Fin 2 → ℂ × ℂ) :
    (markedIncrementMatrix row col (fullPoint a (some i)) scale hs Ω U hU)⁻¹ *ᵥ
      normalizedEquiv scale hs (1, 0, 0, pure) =
    normalizedEquiv scale hs
      (1, fun k => ((signedSite row col scale some i (.inl (k,0)) : ℂ),
                     (signedSite row col scale some i (.inl (k,1)) : ℂ)),
       fun j => (signedSite row col scale some i (.inr j) : ℂ), fun k => Ω (pure k)) := by
  rw [markedIncrementMatrix_inverse, LinearEquiv.symm_apply_apply]
  apply congrArg (normalizedEquiv (I := I) (J := J) scale hs)
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext k
    apply Prod.ext <;> simp [markedSampleShear, sampleShear, labelPeriodFrame, signedSite,
      chartArgument, fullPoint, Q484.Criterion.gridPoint]
  · funext j
    simp [markedSampleShear, sampleShear, labelPeriodFrame, signedSite,
      chartArgument, fullPoint, Q484.Criterion.gridPoint]
    ring

#print axioms inverse_signedSite
#print axioms siteLetters_chart
end Q484.HeightGrid.Direct
