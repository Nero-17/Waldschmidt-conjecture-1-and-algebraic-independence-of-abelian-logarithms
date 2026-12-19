import Q484.Height.ColumnProduct
import Q484.Height.WordReduction
import Q484.Tensor.Relabel

namespace Q484.Height
open Q484.Readout Q484.Upper Q484.Crystal
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {d N : ℕ}
    (idx : Fin d ≃ κ) (A : CoordinateAut κ N)

private theorem orbitGrid_inv :
    (LinearMap.toMatrix' A.toLinearMap).submatrix idx idx *
      (LinearMap.toMatrix' A.symm.toLinearMap).submatrix idx idx = 1 := by
  have h : A.toLinearMap.comp A.symm.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    exact A.apply_symm_apply
  rw [Matrix.submatrix_mul_equiv, ← LinearMap.toMatrix'_comp, h,
    LinearMap.toMatrix'_id, Matrix.submatrix_one_equiv]

def orbitGridUnit : (Matrix (Fin d) (Fin d) (ZMod N))ˣ where
  val := (LinearMap.toMatrix' A.toLinearMap).submatrix idx idx
  inv := (LinearMap.toMatrix' A.symm.toLinearMap).submatrix idx idx
  val_inv := orbitGrid_inv idx A
  inv_val := orbitGrid_inv idx A.symm

theorem orbitGridUnit_mulVec (v : κ → ZMod N) :
    (orbitGridUnit idx A).val.mulVec (v ∘ idx) = A v ∘ idx := by
  let M := LinearMap.toMatrix' A.toLinearMap
  have h : M.mulVec v = A v := LinearMap.toMatrix'_mulVec A.toLinearMap v
  rw [← h]
  funext i
  exact Fintype.sum_equiv idx (fun j => M (idx i) (idx j) * v (idx j))
    (fun j => M (idx i) j * v j) (fun _ => rfl)

def orbitGridWord (k : ℕ) : (Fin k → Fin d) ≃ (Fin k → κ) where
  toFun w := idx ∘ w
  invFun y := idx.symm ∘ y
  left_inv w := by funext i; simp
  right_inv y := by funext i; simp

theorem orbitGridUnit_tensor (k : ℕ) (v : (Fin k → Fin d) → ZMod N) (w : Fin k → Fin d) :
    Q484.Tensor.tensorRelabel k (orbitGridUnit idx A) v w =
      orderedTensor (ZMod N) κ k A (fun y => v (idx.symm ∘ y)) (idx ∘ w) := by
  rw [orderedTensor_apply]
  change (Q484.Tensor.tensorMatrix k (orbitGridUnit idx A).val).mulVec v w = _
  unfold Matrix.mulVec dotProduct
  apply Fintype.sum_equiv (orbitGridWord idx k)
  intro y
  have hy : idx.symm ∘ (orbitGridWord idx k y) = y := (orbitGridWord idx k).symm_apply_apply y
  exact congrArg (fun b => Q484.Tensor.tensorMatrix k (orbitGridUnit idx A).val w y * v b) hy.symm

theorem orbitGridUnit_split {I Γ : Type} [LinearOrder I] [Group Γ]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (e : Fin d ≃ Col I (PairIndex I))
    (ρ : Γ →* (MOneCoords I (ZMod N) ≃ₗ[ZMod N] MOneCoords I (ZMod N)))
    (τ : Γ →* (PureCopies (ZMod N) ≃ₗ[ZMod N] PureCopies (ZMod N)))
    (g : Γ) (x : Fin d → ZMod N) :
    columnSplit I N (((orbitGridUnit e (columnProduct ρ τ g)).val.mulVec x) ∘ e.symm) =
      (ρ g (columnSplit I N (x ∘ e.symm)).1, τ g (columnSplit I N (x ∘ e.symm)).2) := by
  have eq := orbitGridUnit_mulVec e (columnProduct ρ τ g) (x ∘ e.symm)
  rw [Function.comp_assoc, e.symm_comp_self, Function.comp_id] at eq
  rw [eq, Function.comp_assoc, e.self_comp_symm, Function.comp_id, columnProduct_split]

end
#print axioms orbitGridUnit_split
#print axioms orbitGridUnit_tensor
end Q484.Height
