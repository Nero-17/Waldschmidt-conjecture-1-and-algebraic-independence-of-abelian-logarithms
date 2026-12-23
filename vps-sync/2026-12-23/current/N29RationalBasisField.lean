import Q484.CrystalFull.ManyOrbit
import Q484.JointCrystal.CMReferenceIndex

namespace Q484.JointCrystal
open Q484.CrystalFull

variable (k : Type) [Field k] [CharZero k]
    {K D ι : Type} [Field K] [CharZero K] [Algebra k K] [IsScalarTower ℚ k K]
    [Ring D] [Algebra ℚ D]

/-- Every entry of the action belongs to the field of entries on the
original rational basis, even without a finite indexing type. -/
theorem n29RationalActionField (b : Module.Basis ι ℚ D) (T : D →ₗ[ℚ] Frame K) :
    cmOperatorField k (fun i => T (b i)) = cmOperatorField k (fun x => T x) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,r,s⟩,rfl⟩
    exact IntermediateField.subset_adjoin k _ ⟨(b i,r,s),rfl⟩
  · let F := cmOperatorField k (fun i => T (b i))
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨x,r,s⟩,rfl⟩
    change T x r s ∈ F
    have hx : x ∈ Submodule.span ℚ (Set.range b) := by
      rw [b.span_eq]
      exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact IntermediateField.subset_adjoin k _ ⟨(i,r,s),rfl⟩
    | zero =>
      rw [map_zero, Matrix.zero_apply]
      exact F.zero_mem
    | add y z _ _ hy hz =>
      rw [map_add, Matrix.add_apply]
      exact F.add_mem hy hz
    | smul a y _ hy =>
      rw [map_smul, Matrix.smul_apply, Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ k K]
      exact F.mul_mem (F.algebraMap_mem (algebraMap ℚ k a)) hy

/-- Both endpoint systems are read on b. The right action is supplied
only as a function, and cancellation of the comparison gives linearity. -/
theorem n29RationalBasisField (b : Module.Basis ι ℚ D) (ρ : D →ₐ[ℚ] Frame K)
    (N : D → Frame K) (U : Frame K) (detU : U.det = 1)
    (inter : ∀ x, U * N x = ρ x * U) :
    (∃ T : D →ₗ[ℚ] Frame K, ∀ x, T x = N x) ∧
    (∀ x y, N (x + y) = N x + N y) ∧
    (∀ (a : ℚ) x, N (a • x) = a • N x) ∧
    cmOperatorField k (fun i => ρ (b i)) = cmOperatorField k ρ ∧
    cmOperatorField k (fun i => N (b i)) = cmOperatorField k N ∧
    cmOperatorField k (fun i => ρ (b i)) ⊔ cmOperatorField k (fun i => N (b i)) =
      cmOperatorField k ρ ⊔ cmOperatorField k N := by
  have unit : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr (by rw [detU]; exact isUnit_one)
  have add (x y : D) : N (x + y) = N x + N y := by
    apply unit.mul_left_cancel
    rw [inter, map_add, add_mul, mul_add, inter, inter]
  have scalar (a : ℚ) (x : D) : N (a • x) = a • N x := by
    apply unit.mul_left_cancel
    rw [inter, map_smul, smul_mul_assoc, mul_smul_comm, inter]
  let T : D →ₗ[ℚ] Frame K :=
    { toFun := N
      map_add' := add
      map_smul' := scalar }
  have left : cmOperatorField k (fun i => ρ (b i)) = cmOperatorField k ρ :=
    n29RationalActionField k b ρ.toLinearMap
  have right : cmOperatorField k (fun i => N (b i)) = cmOperatorField k N :=
    n29RationalActionField k b T
  exact ⟨⟨T,fun _ => rfl⟩,add,scalar,left,right,by rw [left,right]⟩

#print axioms n29RationalActionField
#print axioms n29RationalBasisField
end Q484.JointCrystal
