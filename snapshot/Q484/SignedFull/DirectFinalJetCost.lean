import Q484.SignedFull.DirectFinalJetMatrix
import Q484.SignedFull.DirectTransportDegree
import Q484.SignedFull.DirectTransportIntegral

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal NumberField MvPolynomial
variable {I J S F : Type} [Field F] [DecidableEq (Col I J)]
    (curve : I → S) (u : S) (n : ℕ) (row col : J → I)
    (χ q : I → MvPolynomial (FinalParam I J S) F)

theorem finalJetMatrix_degree
    (hχ : ∀ i, (χ i).totalDegree ≤ 1) (hq : ∀ i, (q i).totalDegree ≤ 1)
    (i j : Col I J) : (finalJetMatrix F curve u n row col χ q i j).totalDegree ≤ 2 := by
  simp only [finalJetMatrix, Matrix.of_apply]
  refine transportedJet_degree _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ hχ hq ?_ _
  · intro s a b
    simp
  · intro t k
    simp
  · intro t
    simp
  · intro t
    by_cases e : t = j <;> simp [Pi.single_apply,e]

theorem finalJetMatrix_integral [NumberField F]
    (hχ : ∀ i, gridIdealClear ⊤ (χ i)) (hq : ∀ i, gridIdealClear ⊤ (q i))
    (i j : Col I J) : gridIdealClear ⊤ (finalJetMatrix F curve u n row col χ q i j) := by
  classical
  have hX (a : FinalParam I J S) : gridIdealClear ⊤ (X a : MvPolynomial (FinalParam I J S) F) := by
    intro m z _
    refine ⟨z * (X a : MvPolynomial (FinalParam I J S) (𝓞 F)).coeff m, ?_⟩
    rw [map_mul, ← coeff_map, map_X]
  simp only [finalJetMatrix, Matrix.of_apply]
  refine transportedJet_integral _ _ _ _ _ _ _ _ _ _ _
    (fun _ _ _ => hX _) (fun _ _ => hX _) (fun _ => hX _) hχ hq ?_ _
  intro t
  by_cases e : t = j
  · rw [e, Pi.single_eq_same]
    exact gridIdealClear.one _
  · rw [Pi.single_eq_of_ne e]
    exact gridIdealClear.zero _

#print axioms finalJetMatrix_degree
#print axioms finalJetMatrix_integral
end Q484.Signed.Direct
