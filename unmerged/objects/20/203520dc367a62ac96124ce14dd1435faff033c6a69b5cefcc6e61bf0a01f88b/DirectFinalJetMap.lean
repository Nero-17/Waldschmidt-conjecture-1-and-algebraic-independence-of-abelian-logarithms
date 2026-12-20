import Q484.SignedFull.DirectFinalJetMatrix
import Q484.SignedFull.DirectShiftedFrame
namespace Q484.Signed.Direct
open Q484.JointCrystal Q484.Crystal Q484.CrystalFull Matrix MvPolynomial
noncomputable section
set_option maxRecDepth 8192
variable {I J S F : Type} [Field F] [Fintype (Col I J)] [DecidableEq (Col I J)]


variable {K : Type} [Field K]
theorem finalJetMatrix_map_entry (φ : F →+* K) (curve : I → S) (u : S) (n : ℕ)
    (row col : J → I) (χ q : I → MvPolynomial (FinalParam I J S) F)
    (m : MarkIndex I J → K) (B : S → Matrix (Fin 2) (Fin 2) K) (i j : Col I J) :
    eval₂Hom φ (manyEntries m B) (finalJetMatrix F curve u n row col χ q i j) =
      transportedJet B curve n (fun t k => m (.inl (t,k))) (fun t => m (.inr t))
        row col (eval₂Hom φ (manyEntries m B) ∘ χ) (eval₂Hom φ (manyEntries m B) ∘ q)
        (Pi.single j 1) u i := by
  have hs (a : Col I J) :
      eval₂Hom φ (manyEntries m B) ((Pi.single j 1 : Col I J → MvPolynomial (FinalParam I J S) F) a) =
      (Pi.single j 1 : Col I J → K) a := by
    by_cases e : a = j <;> simp [Pi.single_apply,e]
  have hX (a : FinalParam I J S) : eval₂Hom φ (manyEntries m B) (X a) = manyEntries m B a := by
    simp
  cases i <;> simp only [finalJetMatrix, Matrix.of_apply, transportedJet, Matrix.mulVec, dotProduct,
    map_sum, map_mul, map_add, map_sub, map_natCast, hs, hX, Function.comp_apply] <;> rfl

theorem finalJetMatrix_map_single (φ : F →+* K) (curve : I → S) (u : S) (n : ℕ)
    (row col : J → I) (χ q : I → MvPolynomial (FinalParam I J S) F)
    (m : MarkIndex I J → K) (B : Matrix (Fin 2) (Fin 2) K) :
    let z := manyEntries m (fun _ : S => B)
    (finalJetMatrix F curve u n row col χ q).map (eval₂Hom φ z) =
      jetMatrix B (scaledMarks n (fun t k => m (.inl (t,k))) (fun t => m (.inr t)))
        (centralCross row col (eval₂Hom φ z ∘ χ) (eval₂Hom φ z ∘ q)) := by
  intro z
  ext i j : 1
  rw [Matrix.map_apply]
  unfold z
  rw [finalJetMatrix_map_entry, transportedJet_single]
  simp only [jetMatrix, LinearMap.toMatrix'_apply]


theorem finalJetMatrix_direction (φ : F →+* K) (curve : I → S) (u : S) (n : ℕ)
    (row col : J → I) (χ q : I → MvPolynomial (FinalParam I J S) F)
    (m : MarkIndex I J → K) (B U : Matrix (Fin 2) (Fin 2) K) :
    let z := manyEntries m (fun _ : S => B)
    periodMatrix U *ᵥ ((finalJetMatrix F curve u n row col χ q).map (eval₂Hom φ z) *ᵥ jetDirection I J K) =
      rawFrame U B (scaledMarks n (fun t k => m (.inl (t,k))) (fun t => m (.inr t))) := by
  intro z
  rw [finalJetMatrix_map_single φ curve u n row col χ q m B]
  exact jetDirection_image _ _ _ _

#print axioms finalJetMatrix_direction
end
end Q484.Signed.Direct
