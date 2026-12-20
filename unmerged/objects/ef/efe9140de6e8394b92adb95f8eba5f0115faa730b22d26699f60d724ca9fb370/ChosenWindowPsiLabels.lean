import Q484.HeightFull.ChosenManyPsiReindex
import Q484.HeightComplex.FactorModeColumns

namespace Q484.Signed.Direct
open Q484.Height Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal

variable {I : Type} [LinearOrder I]

def windowUpperLabels (I : Type) [LinearOrder I] :
    Sigma (Labels (upperMarks (I:=I))) ≃ PairIndex I where
  toFun
    | ⟨.inl i,j⟩ => ⟨(i,j.val),j.property⟩
    | ⟨.inr _,j⟩ => Empty.elim j
  invFun j := ⟨.inl j.val.1,⟨j.val.2,j.property⟩⟩
  left_inv := by
    rintro ⟨i|i,j⟩
    · rfl
    · exact Empty.elim j
  right_inv := by intro j; rfl

def windowPsiLabels (I : Type) [LinearOrder I] :
    Sigma ((Labels (upperMarks (I:=I))) ∘ (psiAxisEquiv I).symm) ≃ PairIndex I :=
  (psiSigmaReindex (Labels (upperMarks (I:=I)))).symm.trans (windowUpperLabels I)

theorem windowPsiLabels_symm (j : PairIndex I) :
    (windowPsiLabels I).symm j = ⟨.inl j.val.1,⟨j.val.2,j.property⟩⟩ := rfl

theorem windowPsiLabels_row (j : PairIndex I) :
    ((windowPsiLabels I).symm j).1 = .inl j.val.1 := rfl

theorem windowPsiLabels_col (i : I) (j : upperMarks i) :
    (windowPsiLabels I ⟨.inl i,j⟩).val.2 = j.val := rfl

theorem windowPsiLabels_center (j : PairIndex I) :
    (modeColumns I).symm (.center j) = some (.inr
      ((psiSigmaReindex (Labels (upperMarks (I:=I)))).symm ((windowPsiLabels I).symm j))) := rfl

#print axioms windowPsiLabels
#print axioms windowPsiLabels_symm
#print axioms windowPsiLabels_center
end Q484.Signed.Direct
