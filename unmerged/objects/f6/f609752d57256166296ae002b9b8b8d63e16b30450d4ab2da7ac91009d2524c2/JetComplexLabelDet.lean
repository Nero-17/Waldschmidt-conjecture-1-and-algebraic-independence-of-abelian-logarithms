import Q484.JointCrystal.JetDet

namespace Q484.CrystalFull
open Matrix Q484.Crystal Q484.JointCrystal
noncomputable section
variable {ι κ K : Type} [Field K] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]

def jetComplexOrder (ι κ : Type) :
    Col ι κ ≃ (Fin 2 × (ι ⊕ Fin 2)) ⊕ (Unit ⊕ κ ⊕ Fin 2 × Fin 2) where
  toFun
    | .log i a => .inl (a,.inl i)
    | .moving a b => .inl (a,.inr b)
    | .scalar => .inr (.inl ())
    | .center j => .inr (.inr (.inl j))
    | .fixed a b => .inr (.inr (.inr (a,b)))
  invFun
    | .inl (a,.inl i) => .log i a
    | .inl (a,.inr b) => .moving a b
    | .inr (.inl ()) => .scalar
    | .inr (.inr (.inl j)) => .center j
    | .inr (.inr (.inr (a,b))) => .fixed a b
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨a,i|b⟩|(_|j|⟨a,b⟩) <;> rfl

set_option maxHeartbeats 2000000 in
theorem jetComplexLabelDet (B : Matrix (Fin 2) (Fin 2) K) (m : MarkIndex ι κ → K)
    (c : Cross ι κ K) :
    (jetMatrix B m c).det = B.det ^ (Fintype.card ι + 2) := by
  have split : jetMatrix B m c = pureJet ι κ B * jetMatrix 1 m c := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec]
    simp only [pureJet, jetMatrix, LinearMap.toMatrix'_mulVec]
    funext s
    cases s <;> simp [jetMap]
  rw [split,det_mul,jetMatrix_det _ _ _ det_one,mul_one]
  let D := Matrix.fromBlocks (Matrix.blockDiagonal (fun _ : ι ⊕ Fin 2 => B)) 0 0
    (1 : Matrix (Unit ⊕ κ ⊕ Fin 2 × Fin 2) (Unit ⊕ κ ⊕ Fin 2 × Fin 2) K)
  have eq : pureJet ι κ B = D.submatrix (jetComplexOrder ι κ) (jetComplexOrder ι κ) := by
    ext i j
    cases j <;> (try rename_i k b; fin_cases b) <;> cases i <;>
      simp [pureJet,jetMatrix,LinearMap.toMatrix'_apply,jetMap,Pi.single_apply,
        Matrix.mulVec,dotProduct,D,jetComplexOrder,Matrix.blockDiagonal_apply,Matrix.one_apply] <;>
      split_ifs <;> grind
  rw [eq,Matrix.det_submatrix_equiv_self]
  simp [D,Matrix.det_fromBlocks_zero₂₁,Matrix.det_blockDiagonal]

end
end Q484.CrystalFull
