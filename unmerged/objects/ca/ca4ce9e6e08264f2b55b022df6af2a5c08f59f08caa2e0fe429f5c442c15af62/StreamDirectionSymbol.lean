import Q484.SingleCrystal.StreamDirectionForms
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Q484.Height.MarkedProjection Q484.FourierCut Matrix MvPolynomial
noncomputable section
set_option maxHeartbeats 2000000
variable {ι V K : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (h : Fin d ≃ Letter ι) (lift : ι × Fin 5 → V)

def streamDirectionSymbol (K : Type) [Field K] [CharZero K] :
    Matrix (Fin d) (Fin d) (MvPolynomial V K) :=
  ((manyVariableJet ι).submatrix h h).map
    (fun p => rename lift (MvPolynomial.map (algebraMap ℚ K) p))

theorem streamDirectionSymbol_eval [Field K] [CharZero K] (x : V → K) :
    (streamDirectionSymbol h lift K).map (eval x) =
      (manyJetBlock (fun s => fiveShears (fun j => x (lift (s,j))))).submatrix h h := by
  have hf (s : ι) (i j : Fin 2) :
      eval x (rename lift (MvPolynomial.map (algebraMap ℚ K) (manyVariableFrame s i j))) =
        fiveShears (fun k => x (lift (s,k))) i j := by
    fin_cases i <;> fin_cases j <;> simp [manyVariableFrame,fiveShears,upperShear,lowerShear,
      Matrix.mul_apply,Fin.sum_univ_two]
  ext i j
  simp only [streamDirectionSymbol,Matrix.map_apply,Matrix.submatrix_apply,manyVariableJet,
    manyJetBlock,leftFamily,Matrix.of_apply]
  split <;> cases (h i).1 <;> simp [Matrix.one_apply,hf,apply_ite]

theorem streamDirectionSymbol_row (A : Q484.CrystalFull.Frame ℂ) (ha : A.det ≠ 0)
    (x : V → ℂ) (i : Option ι × Fin 2) (r : Fin 2) (l : Fin d) :
    manyPairRow h A (fun _ => A) i r (symbolDirections
      (manyBoxBasis h A (fun s => A * fiveShears (fun j => x (lift (s,j))))) l) =
      eval x (streamDirectionSymbol h lift ℂ (h.symm (i.1,r,i.2)) l) := by
  rw [streamDirectionRow h A ha]
  change _ = ((streamDirectionSymbol h lift ℂ).map (eval x)) (h.symm (i.1,r,i.2)) l
  rw [streamDirectionSymbol_eval,Matrix.submatrix_apply,Equiv.apply_symm_apply]
  rfl

#print axioms streamDirectionSymbol_eval
#print axioms streamDirectionSymbol_row
end
end Q484.JointCrystal

