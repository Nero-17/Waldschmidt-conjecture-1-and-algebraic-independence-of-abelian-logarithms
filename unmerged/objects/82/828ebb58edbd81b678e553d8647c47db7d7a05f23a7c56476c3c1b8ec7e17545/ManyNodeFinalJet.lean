import Q484.JointCrystal.ManyNodeAllFrequency
import Q484.SignedFull.DirectFinalJetMap
namespace Q484.JointCrystal
open Q484.Signed.Direct Q484.Crystal Q484.CrystalFull Matrix MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
variable {I J S F : Type} [Field F] [Fintype (Col I J)] [DecidableEq (Col I J)]
    {d : ℕ} (h : Fin d ≃ Col I J)
    (curve : I → S) (u : S) (n : ℕ)
    (row col : J → I) (χ q : I → MvPolynomial (FinalParam I J S) F)
    (m : MarkIndex I J → ℂ) (B : S → Matrix (Fin 2) (Fin 2) ℂ) (τ : F →+* ℂ)

def manyNodeDirection :=
  ((finalJetMatrix F curve u n row col χ q).map (eval₂Hom τ (manyEntries m B))).submatrix h h

theorem manyNodeFinalJet (t : Fin d → ℤ) (i j : Fin d) :
    manyNodeAxisFlow (manyNodeDirection h curve u n row col χ q m B τ) t i j =
      (transportedJet B curve n (fun a k => m (.inl (a,k))) (fun a => m (.inr a))
        row col (eval₂Hom τ (manyEntries m B) ∘ χ) (eval₂Hom τ (manyEntries m B) ∘ q)
        (Pi.single (h i) 1) u (h j)) * (t i : ℂ) := by
  simp only [manyNodeAxisFlow,Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,
    mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,manyNodeDirection,
    Matrix.submatrix_apply,Matrix.map_apply,finalJetMatrix_map_entry]

#print axioms manyNodeFinalJet
end
end Q484.JointCrystal

