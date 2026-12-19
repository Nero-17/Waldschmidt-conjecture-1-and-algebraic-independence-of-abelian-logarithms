import Q484.HeightFull.Rank61SingleStage
import Q484.Main.SelectedSequence

namespace Q484.Height
open Q484.Main Q484.Stopping Q484.Readout Q484.Crystal
open scoped Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

def singlePullRow28 (k : ℕ) (f : (Fin k → Col I J) → ℤ)
    (u : Fin k → SingleCol I J) : ℤ :=
  ∑ v : Fin k → Col I J, if collapseCol ∘ v = u then f v else 0

def singlePullForms28 (k : ℕ) (forms : Set ((Fin k → Col I J) → ℤ)) :
    Set ((Fin k → SingleCol I J) → ℤ) :=
  singlePullRow28 k '' forms

theorem singlePullEval28 (k : ℕ) (f : (Fin k → Col I J) → ℤ)
    (y : (Fin k → SingleCol I J) → ℂ) :
    integralForm ℂ (singlePullRow28 k f) y = integralForm ℂ f (diagonalTensor ℂ k y) := by
  change (∑ u, (singlePullRow28 k f u : ℂ) * y u) =
    ∑ v, (f v : ℂ) * y (collapseCol ∘ v)
  simp only [singlePullRow28, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [ite_mul]

theorem singlePullMem28 (k : ℕ) (forms : Set ((Fin k → Col I J) → ℤ))
    (y : (Fin k → SingleCol I J) → ℂ) :
    y ∈ equationSpace ℂ (singlePullForms28 k forms) ↔
      diagonalTensor ℂ k y ∈ equationSpace ℂ forms := by
  rw [equationSpace_iff, equationSpace_iff]
  simp only [singlePullForms28, Set.forall_mem_image, singlePullEval28]

theorem singlePullIntegral28 (k : ℕ) (forms : Set ((Fin k → Col I J) → ℤ))
    (y : (Fin k → SingleCol I J) → ℤ) :
    y ∈ integralSolutions (singlePullForms28 k forms) ↔
      diagonalTensor ℤ k y ∈ integralSolutions forms := by
  rw [integralSolutions_complex, integralSolutions_complex, singlePullMem28]
  rfl

def singlePullEquiv28 (k : ℕ) (forms : Set ((Fin k → Col I J) → ℤ))
    (diag : ∀ x ∈ integralSolutions forms, diagonalTensor ℤ k (selectTensor ℤ k x) = x) :
    integralSolutions (singlePullForms28 k forms) ≃ₗ[ℤ] integralSolutions forms where
  toFun y := ⟨diagonalTensor ℤ k y.val, (singlePullIntegral28 k forms y.val).mp y.property⟩
  invFun x := ⟨selectTensor ℤ k x.val, (singlePullIntegral28 k forms _).mpr
    ((diag x.val x.property).symm ▸ x.property)⟩
  left_inv y := Subtype.ext (select_diagonalTensor ℤ k y.val)
  right_inv x := Subtype.ext (diag x.val x.property)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem singlePullIndex28 (k : ℕ) (forms : Set ((Fin k → Col I J) → ℤ))
    (diag : ∀ x ∈ integralSolutions forms, diagonalTensor ℤ k (selectTensor ℤ k x) = x)
    (pool : Finset ℕ) (q : ℕ) :
    sampledIndex (singlePullForms28 k forms) pool q = sampledIndex forms pool q := by
  unfold sampledIndex
  rw [(singlePullEquiv28 k forms diag).finrank_eq]

#print axioms singlePullIndex28
end
end Q484.Height
