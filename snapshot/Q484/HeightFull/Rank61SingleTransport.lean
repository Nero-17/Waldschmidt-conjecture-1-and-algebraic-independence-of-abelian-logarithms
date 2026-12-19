import Q484.HeightFull.Rank61SingleMatrix
import Q484.HeightFull.ChosenTransportMatrix
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Matrix MvPolynomial
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

def singleTransport (row col : J → I) (F : Type) [Field F] :
    Matrix (SingleCol I J) (SingleCol I J) (MvPolynomial (MarkParam I J) F) :=
  Matrix.of fun i j => ∑ k : Col I J,
    if collapseCol k = j then chosenTransportMatrix row col F (selectCol i) k else 0

theorem singleTransport_map (row col : J → I) {F : Type} [Field F] (φ : F →+* ℂ)
    (x : MarkParam I J → ℂ) :
    (singleTransport row col F).map (eval₂Hom φ x) = singleMatrix (shearMatrix row col x) := by
  ext i j
  rw [← chosenTransportMatrix_map row col φ x,
    show singleMatrix ((chosenTransportMatrix row col F).map (eval₂Hom φ x)) i j =
      (singleMatrix ((chosenTransportMatrix row col F).map (eval₂Hom φ x)) *ᵥ Pi.single j 1) i by
        simp [Matrix.mulVec,dotProduct,Pi.single_apply],
    singleMatrix_apply,Function.comp_apply,Matrix.mulVec,dotProduct,
    Matrix.map_apply,singleTransport,Matrix.of_apply,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : collapseCol k = j <;> simp [h,Function.comp_apply,Pi.single_apply]

theorem rank61SingleTransport (row col : J → I) {F : Type} [Field F] (φ : F →+* ℂ)
    (x : MarkParam I J → ℂ) (n : ℂ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) :
    U.det • singleMatrix (markedIncrementMatrix row col x n hn Ω U hτ) =
      singleMatrix (samplePeriodMatrix I J U) * (singleTransport row col F).map (eval₂Hom φ x) := by
  rw [singleTransport_map]
  exact (singleMatrix_increment row col x n hn Ω U hτ hU).2
#print axioms rank61SingleTransport
end
end Q484.HeightGrid