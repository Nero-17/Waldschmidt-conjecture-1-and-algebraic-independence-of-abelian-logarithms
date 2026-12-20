import Q484.SignedFull.DirectRegManyTransport
import Q484.JointCrystal.JetDet
import Q484.CrystalFull.ManyCharts

namespace Q484.Signed.Direct
open Q484.JointCrystal Q484.Crystal Q484.CrystalFull Matrix MvPolynomial
noncomputable section
set_option maxRecDepth 8192
variable {I J S F : Type} [Field F] [Fintype (Col I J)] [DecidableEq (Col I J)]

abbrev FinalParam (I J S : Type) := MarkIndex I J ⊕ Slots S

def finalJetMatrix (F : Type) [Field F] (curve : I → S) (u : S) (n : ℕ)
    (row col : J → I) (χ q : I → MvPolynomial (FinalParam I J S) F) :
    Matrix (Col I J) (Col I J) (MvPolynomial (FinalParam I J S) F) :=
  Matrix.of fun i j => transportedJet
    (fun s => Matrix.of fun a b => X (.inr (s,a,b))) curve n
    (fun t k => X (.inl (.inl (t,k)))) (fun t => X (.inl (.inr t)))
    row col χ q (Pi.single j 1) u i

theorem finalJetMatrix_entry (curve : I → S) (u : S) (n : ℕ)
    (row col : J → I) (χ q : I → MvPolynomial (FinalParam I J S) F)
    (m : MarkIndex I J → F) (B : S → Matrix (Fin 2) (Fin 2) F) (i j : Col I J) :
    eval (manyEntries m B) (finalJetMatrix F curve u n row col χ q i j) =
      transportedJet B curve n (fun t k => m (.inl (t,k))) (fun t => m (.inr t))
        row col (eval (manyEntries m B) ∘ χ) (eval (manyEntries m B) ∘ q)
        (Pi.single j 1) u i := by
  have hs (a : Col I J) :
      eval (manyEntries m B) ((Pi.single j 1 : Col I J → MvPolynomial (FinalParam I J S) F) a) =
      (Pi.single j 1 : Col I J → F) a := by
    by_cases e : a = j <;> simp [Pi.single_apply,e]
  cases i <;> simp only [finalJetMatrix, Matrix.of_apply, transportedJet, Matrix.mulVec, dotProduct,
    map_sum, map_mul, map_add, map_sub, map_natCast, hs, eval_X, Function.comp_apply] <;> rfl

theorem finalJetMatrix_single (curve : I → S) (u : S) (n : ℕ)
    (row col : J → I) (χ q : I → MvPolynomial (FinalParam I J S) F)
    (m : MarkIndex I J → F) (B : Matrix (Fin 2) (Fin 2) F) :
    let z := manyEntries m (fun _ : S => B)
    (finalJetMatrix F curve u n row col χ q).map (eval z) =
      jetMatrix B (scaledMarks n (fun t k => m (.inl (t,k))) (fun t => m (.inr t)))
        (centralCross row col (eval z ∘ χ) (eval z ∘ q)) := by
  intro z
  ext i j : 1
  rw [Matrix.map_apply]
  unfold z
  rw [finalJetMatrix_entry, transportedJet_single]
  simp only [jetMatrix, LinearMap.toMatrix'_apply]

#print axioms finalJetMatrix_single
end
end Q484.Signed.Direct
