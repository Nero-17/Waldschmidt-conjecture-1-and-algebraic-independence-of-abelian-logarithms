import Q484.SignedFull.ScalarContract

namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
noncomputable section

variable {I J F : Type} [Field F] [CharZero F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)
    (D : MvPolynomial (MarkParam I J) F)

theorem scalarRegisterBounds (φ : MvPolynomial (MarkParam I J) F →+* ℂ)
    (P : Word I J r → MvPolynomial (MarkParam I J) F)
    (hP : P = chartWords r id D 0)
    (Y₀ : Word I J r → ℂ) {tolerance total : ℝ} (ht : tolerance ≤ total) :
    ∃ δ₀ ε₀ : ℝ,
      ‖φ D - ∑ b, φ (P b) * pureCoordinates (2*r) (direction I J ℂ) b‖ ≤ δ₀ ∧
      ∑ b, ‖φ (P b) - φ (P b)‖ ≤ ε₀ ∧
      ε₀ * ‖Y₀‖ + (δ₀ + ε₀) * ‖Y₀ (fun _ => .scalar)‖ + tolerance ≤ total := by
  refine ⟨0, 0, ?_, by simp, by simpa using ht⟩
  rw [hP, Finset.sum_eq_single_of_mem (fun _ => .scalar) (Finset.mem_univ _)]
  · simp [scalarChartWords, pureCoordinates, direction, rawFrame]
  · intro w _ hw
    simp [scalarChartWords, hw]

theorem scalarSliceWords {X Y W Z : Type} [Fintype X] [DecidableEq X]
    (ops : Z → Matrix X X (MvPolynomial (MarkParam I J) F)) (words : W → List Z)
    (out : Matrix Y X F) (input : Matrix X Y F) (c : F) (l : W × Y) (k : Y) :
    (fun w : Word I J r => C c * sliceMatrix ops words
      ((if w = (fun _ => .scalar) then out else 0).map C) (input.map C) l k) =
      chartWords r id (C c * sliceMatrix ops words (out.map C) (input.map C) l k) 0 := by
  funext w
  rw [scalarChartWords]
  split
  · rfl
  · have hz : (0 : Matrix Y X F).map (C : F →+* MvPolynomial (MarkParam I J) F) = 0 := by
      ext i j : 1
      simp
    simp [hz, sliceMatrix]

theorem scalarSlicePair {X Y W Z : Type} [Fintype X] [DecidableEq X]
    (ops : Z → Matrix X X F) (words : W → List Z)
    (out : Matrix Y X F) (input : Matrix X Y F) (c : F) (l : W × Y) (k : Y)
    {K : Type} [NormedField K] (σ : F →+* K) (point : MarkParam I J → K)
    {B δ : ℝ} (hpair : ∀ w : Word I J r, localPair B δ
      (σ (c * sliceMatrix ops words (if w = (fun _ => .scalar) then out else 0) input l k))
      (eval point (MvPolynomial.map σ (chartWords r id D 0 w)))) :
    localPair B δ (σ (c * sliceMatrix ops words out input l k))
      (eval point (MvPolynomial.map σ D)) := by
  simpa only [scalarChartWords, if_true] using hpair (fun _ => .scalar)

#print axioms scalarRegisterBounds
#print axioms scalarSliceWords
#print axioms scalarSlicePair
end
end Q484.HeightGrid
