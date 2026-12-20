import Q484.SignedFull.SingleSelectedBasis28
import Q484.SignedFull.SinglePullForms28
import Q484.HeightFull.ChosenCutBasis
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Stopping Q484.Main
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
theorem singlePullRationalBasis29 {k height : ℕ}
    (F : Set ((Fin k → Col I J) → ℤ))
    (φ : ((Fin k → Col I J) → ℚ) →ₗ[ℚ] ℚ)
    (inv : ∀ x ∈ equationSpace ℚ F, diagonalTensor ℚ k (selectTensor ℚ k x) = x) :
    let V := equationSpace ℚ F ⊓ LinearMap.ker φ
    let W := equationSpace ℚ (singlePullForms28 k F) ⊓ LinearMap.ker (φ.comp (diagonalTensor ℚ k))
    (∃ n : ℕ, ∃ B : Module.Basis (Fin n) ℤ (rationalLattice V),
      (∀ i a, |(B i).val a| ≤ (2:ℤ)^height) ∧
      V = Submodule.span ℚ (Set.range fun i => fun a => ((B i).val a : ℚ))) →
    W = V.comap (diagonalTensor ℚ k) ∧
    Module.finrank ℚ W = Module.finrank ℚ V ∧
    ∃ n : ℕ, ∃ v : Module.Basis (Fin n) ℤ (rationalLattice W),
      (∀ i a, |(v i).val a| ≤ (2:ℤ)^height) ∧
      W = Submodule.span ℚ (Set.range fun i => fun a => ((v i).val a : ℚ)) := by
  intro V W basis
  have evalQ (f : (Fin k → Col I J) → ℤ) (y : (Fin k → SingleCol I J) → ℚ) :
      integralForm ℚ (singlePullRow28 k f) y = integralForm ℚ f (diagonalTensor ℚ k y) := by
    change (∑ u, (singlePullRow28 k f u : ℚ) * y u) =
      ∑ v, (f v : ℚ) * y (collapseCol ∘ v)
    simp only [singlePullRow28, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [ite_mul]
  have eq : W = V.comap (diagonalTensor ℚ k) := by
    ext y
    change (y ∈ equationSpace ℚ (singlePullForms28 k F) ∧ φ (diagonalTensor ℚ k y) = 0) ↔
      diagonalTensor ℚ k y ∈ equationSpace ℚ F ∧ φ (diagonalTensor ℚ k y) = 0
    rw [equationSpace_iff, equationSpace_iff]
    simp only [singlePullForms28, Set.forall_mem_image, evalQ]
  have hi : ∀ x ∈ V, diagonalTensor ℚ k (selectTensor ℚ k x) = x := fun x hx => inv x hx.1
  let τ : W ≃ₗ[ℚ] V :=
    { toFun := fun y => ⟨diagonalTensor ℚ k y.val, eq.le y.property⟩
      invFun := fun x => ⟨selectTensor ℚ k x.val, by
        rw [eq]
        change diagonalTensor ℚ k (selectTensor ℚ k x.val) ∈ V
        rw [hi x.val x.property]
        exact x.property⟩
      left_inv := fun y => Subtype.ext (select_diagonalTensor ℚ k y.val)
      right_inv := fun x => Subtype.ext (hi x.val x.property)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨eq,τ.finrank_eq,?_⟩
  rw [eq]
  exact singleDiagonalBasis28 V hi basis
#print axioms singlePullRationalBasis29
end Q484.HeightGrid
