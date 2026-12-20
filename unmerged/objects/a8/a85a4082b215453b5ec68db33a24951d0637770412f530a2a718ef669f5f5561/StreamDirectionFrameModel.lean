import Q484.SingleCrystal.StreamDirectionSymbol
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Q484.Height.MarkedProjection Q484.FourierCut Matrix MvPolynomial
noncomputable section
set_option maxHeartbeats 2000000
variable {ι V K F : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (h : Fin d ≃ Letter ι) (lift : ι × Fin 5 → V)
  [Field K] [CharZero K] [Field F] [Algebra K F]

def streamDirectionEvalFrame (x : V → K) (l : Fin d) :
    Q484.Height.MarkedProjection.Frame (fun _ : Option ι × Fin 2 => Empty) K :=
  ⟨0,fun i => eval x (streamDirectionSymbol h lift K (h.symm (i.1,0,i.2)) l),
    fun i => eval x (streamDirectionSymbol h lift K (h.symm (i.1,1,i.2)) l),
    fun _ j => Empty.elim j⟩

theorem streamDirectionFrameModel (A : Q484.CrystalFull.Frame ℂ) (ha : A.det ≠ 0)
    (x : V → K) (τ : F →+* ℂ)
    (E : Option ι × Fin 2 → EllipticChart (fun _ : Option ι × Fin 2 => Empty)) :
    let M := manyBoxBasis h A (fun s => A * fiveShears (fun j => τ (algebraMap K F (x (lift (s,j))))))
    let P := manyPairForms h A (fun _ => A)
    let a := streamDirectionEvalFrame h lift x
    (∀ l, P.x (symbolDirections M l) = τ (algebraMap K F (a l).scalar)) ∧
    (∀ i l, P.z i (symbolDirections M l) = τ (algebraMap K F ((a l).z i))) ∧
    (∀ i l, P.t i (symbolDirections M l) = τ (algebraMap K F ((a l).t i))) ∧
    (∀ i j l, P.γ i j (symbolDirections M l) =
      τ (algebraMap K F ((a l).alpha i j)) - (E i).ζ ((E i).q i j) * τ (algebraMap K F ((a l).z i)) +
        (E i).q i j * τ (algebraMap K F ((a l).t i))) := by
  intro M P a
  have row (i : Option ι × Fin 2) (r : Fin 2) (l : Fin d) :
      manyPairRow h A (fun _ => A) i r (symbolDirections M l) =
        τ (algebraMap K F (eval x (streamDirectionSymbol h lift K (h.symm (i.1,r,i.2)) l))) := by
    change _ = τ (algebraMap K F (((streamDirectionSymbol h lift K).map (eval x)) (h.symm (i.1,r,i.2)) l))
    rw [streamDirectionSymbol_eval,Matrix.submatrix_apply,Equiv.apply_symm_apply]
    unfold M
    rw [streamDirectionRow h A ha]
    simp only [manyJetBlock,leftFamily,Matrix.of_apply]
    split
    · generalize (h l).2.1 = k
      cases i.1 <;> fin_cases r <;> fin_cases k <;> simp [Matrix.one_apply,apply_ite,fiveShears,upperShear,lowerShear,
        Matrix.mul_apply,Fin.sum_univ_two]
    · simp
  exact ⟨fun l => by simp [P,a,streamDirectionEvalFrame,manyPairForms],
    fun i l => row i 0 l, fun i l => row i 1 l, fun _ j => Empty.elim j⟩

#print axioms streamDirectionFrameModel
end
end Q484.JointCrystal

