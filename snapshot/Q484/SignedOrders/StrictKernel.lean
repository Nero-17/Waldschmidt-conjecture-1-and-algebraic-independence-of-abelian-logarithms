import Q484.SignedFull.Strict

namespace Q484.Signed
open Matrix Module

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]
  [Fintype ι] [DecidableEq ι]

/-- Construct the matrix in the strict regulator from the logarithm.
The column index is small even for a large coefficient field. -/
theorem strictKernelMatrix (q : ι → L) :
    ∃ (n : ℕ) (C : Matrix ι (Fin n) L), Function.Injective C.mulVec ∧
      ∀ x, q ⬝ᵥ x = 0 ↔ ∃ y, C *ᵥ y = x := by
  let f : (ι → L) →ₗ[L] L :=
    { toFun := fun x => q ⬝ᵥ x
      map_add' := fun x y => dotProduct_add q x y
      map_smul' := fun a x => by simp [dotProduct_smul] }
  let U := LinearMap.ker f
  let e := (Module.finBasis L U).equivFun.symm
  let g := U.subtype.comp e.toLinearMap
  refine ⟨finrank L U, LinearMap.toMatrix' g, ?_, ?_⟩
  · intro x y h
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at h
    exact e.injective (Subtype.ext h)
  · intro x
    simp only [LinearMap.toMatrix'_mulVec]
    constructor
    · intro hx
      let u : U := ⟨x, hx⟩
      exact ⟨e.symm u, congrArg U.subtype (e.apply_symm_apply u)⟩
    · rintro ⟨y,rfl⟩
      exact (e y).property

/-- Nondegeneracy on the logarithmic kernel, with no chosen strict basis. -/
theorem strictKernelAC [Nonempty ι] (q : ι → L) (H : Sym2 ι → L)
    (hi : AlgebraicIndependent K (Sum.elim q H)) (l : L) (hl : l ≠ 0) :
    ∃ (n : ℕ) (C : Matrix ι (Fin n) L), Function.Injective C.mulVec ∧
      (∀ x, q ⬝ᵥ x = 0 ↔ ∃ y, C *ᵥ y = x) ∧
      (Cᵀ * (l • (Matrix.of fun i j => H s(i,j))) * C).det ≠ 0 := by
  obtain ⟨n,C,hinj,hker⟩ := strictKernelMatrix q
  refine ⟨n,C,hinj,hker,?_⟩
  simpa only [zero_smul, add_zero] using strictAC q H hi l hl 0 C hinj hker

#print axioms strictKernelAC
end Q484.Signed
