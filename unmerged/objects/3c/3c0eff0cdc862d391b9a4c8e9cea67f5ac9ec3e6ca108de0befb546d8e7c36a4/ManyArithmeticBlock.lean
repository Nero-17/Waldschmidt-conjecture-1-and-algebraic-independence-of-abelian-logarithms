import Q484.CrystalFull.ManyLeft
import Q484.JointCrystal.ManyNode

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Matrix
noncomputable section
variable {σ K : Type} [DecidableEq σ] [Fintype σ] [Field K]

def manyDirection (σ K : Type) [Field K] (i : Letter σ) : K :=
  (1 : Frame K) i.2.1 i.2.2

def manyJetBlock (B : σ → Frame K) : Matrix (Letter σ) (Letter σ) K :=
  leftFamily (fun i => i.elim 1 B)

def manyPeriodBlock (σ : Type) [DecidableEq σ] (U : Frame K) :
    Matrix (Letter σ) (Letter σ) K := leftFamily (fun _ => U)

def manyBlockIndex (σ : Type) : Letter σ ≃ Fin 2 × (Option σ × Fin 2) where
  toFun i := (i.2.1,i.1,i.2.2)
  invFun i := (i.2.1,i.1,i.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem manyJetBlock_det (B : σ → Frame K) (hb : ∀ s, (B s).det = 1) :
    (manyJetBlock B).det = 1 := by
  let A (i : Option σ × Fin 2) : Frame K := i.1.elim 1 B
  have e : manyJetBlock B =
      (Matrix.blockDiagonal A).submatrix (manyBlockIndex σ) (manyBlockIndex σ) := by
    ext ⟨i,j,k⟩ ⟨l,m,n⟩
    simp [manyJetBlock,leftFamily,Matrix.blockDiagonal_apply,manyBlockIndex,A]
  rw [e,Matrix.det_submatrix_equiv_self,Matrix.det_blockDiagonal]
  apply Finset.prod_eq_one
  rintro ⟨_|i,j⟩ _
  · exact Matrix.det_one
  · exact hb i

theorem manyLeft_apply (U : Option σ → Frame K) (x : Letter σ → K) (i : Letter σ) :
    (leftFamily U *ᵥ x) i = ∑ k : Fin 2, U i.1 i.2.1 k * x (i.1,k,i.2.2) := by
  have he (j : Letter σ) : leftFamily U i j =
      ∑ k : Fin 2, if j = (i.1,k,i.2.2) then U i.1 i.2.1 k else 0 := by
    rcases j with ⟨r,u,v⟩
    by_cases hr : i.1 = r
    · subst r
      by_cases hv : i.2.2 = v
      · subst v
        simp [leftFamily]
      · simp [leftFamily,hv,Ne.symm hv]
    · simp [leftFamily,hr,Ne.symm hr]
  simp only [Matrix.mulVec,dotProduct,he,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem manyDirection_image (U : Frame ℂ) (B : σ → Frame ℂ) :
    manyPeriodBlock σ U *ᵥ (manyJetBlock B *ᵥ manyDirection σ ℂ) =
      pairEntry U (fun s => U * B s) := by
  funext i
  have act (j : Letter σ) :
      (manyJetBlock B *ᵥ manyDirection σ ℂ) j = (j.1.elim (1 : Frame ℂ) B) j.2.1 j.2.2 := by
    rw [manyJetBlock,manyLeft_apply]
    exact congrArg (fun M : Frame ℂ => M j.2.1 j.2.2) (Matrix.mul_one (j.1.elim (1 : Frame ℂ) B))
  rw [manyPeriodBlock,manyLeft_apply]
  simp only [act]
  rcases i with ⟨_|s,j,k⟩
  · exact congrArg (fun M : Frame ℂ => M j k) (Matrix.mul_one U)
  · rfl

end
end Q484.JointCrystal
