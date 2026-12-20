import Q484.SignedFull.DirectFinalJetMatrix
import Q484.HeightGrid.SamplesMatrix

namespace Q484.HeightGrid
open Q484.Height Q484.Signed.Direct Q484.Crystal Q484.JointCrystal Matrix MvPolynomial
noncomputable section
variable {I J K : Type} [Fintype J] [DecidableEq J] [Field K]
  [Fintype (Col I J)] [DecidableEq (Col I J)]
  (row col : J → I) (z : MarkParam I J → K)

theorem chosenTransportShear (n : ℕ) (hn : (n:K) ≠ 0) (x : Col I J → K) :
    transportedJet (fun _ : Unit => (1 : Matrix (Fin 2) (Fin 2) K)) (fun _ => ()) n
      (fun i a => -z (.inl (.inl (i,a))) / n) (fun j => -z (.inl (.inr j)) / n)
      row col (fun i => z (.inr i)) (fun i => z (.inl (.inl (i,0)))) x () =
    shearMatrix row col z *ᵥ x := by
  rw [shearMatrix, LinearMap.toMatrix'_mulVec]
  funext i
  change _ = cross row col z Finset.univ x i + shift z i * x .scalar
  cases i <;> simp [transportedJet, cross, shift] <;> field_simp <;> ring

def chosenTransportMatrix (row col : J → I) (K : Type) [CommRing K] :
    Matrix (Col I J) (Col I J) (MvPolynomial (MarkParam I J) K) :=
  Matrix.of fun i j => transportedJet (fun _ : Unit => 1) (fun _ => ()) 1
    (fun t a => -X (.inl (.inl (t,a)))) (fun j => -X (.inl (.inr j)))
    row col (fun t => X (.inr t)) (fun t => X (.inl (.inl (t,0)))) (Pi.single j 1) () i

theorem chosenTransportMatrix_eval :
    (chosenTransportMatrix row col K).map (eval z) = shearMatrix row col z := by
  ext i j
  rw [shearMatrix, LinearMap.toMatrix'_apply]
  change eval z (chosenTransportMatrix row col K i j) =
    cross row col z Finset.univ (Pi.single j 1) i + shift z i * (Pi.single j (1:K) : Col I J → K) .scalar
  have h (a : Col I J) : eval z ((Pi.single j 1 : Col I J → MvPolynomial (MarkParam I J) K) a) =
      (Pi.single j 1 : Col I J → K) a := by
    by_cases ha : a = j <;> simp [Pi.single_apply,ha]
  cases i <;> simp only [chosenTransportMatrix, Matrix.of_apply, transportedJet, one_mulVec,
    Nat.cast_one, one_mul, map_sub, map_mul, map_add, map_neg, eval_X, h, cross, shift,
    Finset.mem_univ, if_true] <;> ring

theorem chosenTransportIncrement (x : MarkParam I J → ℂ)
    (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hτ : U.det ≠ 0) (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) :
    U.det • markedIncrementMatrix row col x n hn Ω U hτ =
      samplePeriodMatrix I J U * (chosenTransportMatrix row col ℂ).map (eval x) := by
  rw [chosenTransportMatrix_eval]
  exact markedIncrementMatrix_eq row col x n hn Ω U hτ hU

theorem chosenTransportMatrix_map {L : Type} [Field L] (φ : K →+* L) (x : MarkParam I J → L) :
    (chosenTransportMatrix row col K).map (eval₂Hom φ x) = shearMatrix row col x := by
  ext i j
  rw [shearMatrix, LinearMap.toMatrix'_apply]
  change eval₂Hom φ x (chosenTransportMatrix row col K i j) =
    cross row col x Finset.univ (Pi.single j 1) i + shift x i * (Pi.single j (1:L) : Col I J → L) .scalar
  have h (a : Col I J) : eval₂Hom φ x ((Pi.single j 1 : Col I J → MvPolynomial (MarkParam I J) K) a) =
      (Pi.single j 1 : Col I J → L) a := by
    by_cases ha : a = j <;> simp [Pi.single_apply,ha]
  cases i <;> simp only [chosenTransportMatrix, Matrix.of_apply, transportedJet, one_mulVec,
    Nat.cast_one, one_mul, map_sub, map_mul, map_add, map_neg, eval₂Hom_X', h, cross, shift,
    Finset.mem_univ, if_true] <;> ring

theorem chosenTransportIncrement_map (φ : K →+* ℂ) (x : MarkParam I J → ℂ)
    (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hτ : U.det ≠ 0) (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) :
    U.det • markedIncrementMatrix row col x n hn Ω U hτ =
      samplePeriodMatrix I J U * (chosenTransportMatrix row col K).map (eval₂Hom φ x) := by
  rw [chosenTransportMatrix_map]
  exact markedIncrementMatrix_eq row col x n hn Ω U hτ hU

#print axioms chosenTransportMatrix_map
#print axioms chosenTransportIncrement_map
#print axioms chosenTransportShear
#print axioms chosenTransportMatrix_eval
#print axioms chosenTransportIncrement
end
end Q484.HeightGrid
