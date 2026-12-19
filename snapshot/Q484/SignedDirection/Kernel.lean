import Q484.SignedFull.Strict

namespace Q484.Signed
open Module Matrix

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [Field L]

theorem strictKernel (q : ι → L) :
    ∃ (n : ℕ) (C₀ : Matrix ι (Fin n) L), Function.Injective C₀.mulVec ∧
      ∀ x, q ⬝ᵥ x = 0 ↔ ∃ y, C₀ *ᵥ y = x := by
  let f : (ι → L) →ₗ[L] L :=
    { toFun := fun x => q ⬝ᵥ x
      map_add' := fun x y => dotProduct_add q x y
      map_smul' := fun a x => dotProduct_smul a q x }
  let U := LinearMap.ker f
  let e := (Module.finBasis L U).equivFun.symm
  let g := U.subtype.comp e.toLinearMap
  refine ⟨finrank L U, LinearMap.toMatrix' g, ?_, ?_⟩
  · intro x y h
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at h
    exact e.injective (Subtype.ext h)
  · intro x
    constructor
    · intro hx
      let z : U := ⟨x, hx⟩
      refine ⟨e.symm z, ?_⟩
      rw [LinearMap.toMatrix'_mulVec]
      change (e (e.symm z) : ι → L) = x
      rw [e.apply_symm_apply]
    · rintro ⟨y, rfl⟩
      rw [LinearMap.toMatrix'_mulVec]
      exact (e y).property

theorem strictAC_exists [CharZero L] [Nonempty ι]
    (q : ι → L) (H : Sym2 ι → L) (hi : AlgebraicIndependent ℚ (Sum.elim q H))
    (d : L) (hd : d ≠ 0) :
    ∃ (n : ℕ) (C₀ : Matrix ι (Fin n) L), Function.Injective C₀.mulVec ∧
      (∀ x, q ⬝ᵥ x = 0 ↔ ∃ y, C₀ *ᵥ y = x) ∧
      (C₀ᵀ * ((-2/d) • (Matrix.of fun i j => H s(i,j))) * C₀).det ≠ 0 := by
  obtain ⟨n,C₀,hinj,hker⟩ := strictKernel q
  refine ⟨n,C₀,hinj,hker,?_⟩
  simpa only [zero_smul, add_zero] using
    strictAC q H hi (-2/d) (div_ne_zero (neg_ne_zero.mpr two_ne_zero) hd) 0 C₀ hinj hker

#print axioms strictAC_exists
end Q484.Signed
