import JActualHeightLatticeLift
namespace Q484.Height
open Matrix
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

private theorem fine20BasisOfUnit {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis I R M) (y : I → M)
    (hu : IsUnit (Matrix.of (fun i j => b.repr (y j) i)).det) :
    ∃ b' : Module.Basis I R M, ∀ j, b' j = y j := by
  let A : Matrix I I R := Matrix.of fun i j => b.repr (y j) i
  have hA : IsUnit A.det := hu
  let e : (I → R) ≃ₗ[R] (I → R) :=
    { Matrix.toLin' A with
      invFun := Matrix.toLin' A⁻¹
      left_inv := by
        intro x
        change A⁻¹ *ᵥ (A *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
      right_inv := by
        intro x
        change A *ᵥ (A⁻¹ *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec] }
  refine ⟨(Pi.basisFun R I).map (e.trans b.equivFun.symm), ?_⟩
  intro j
  apply b.equivFun.injective
  rw [Module.Basis.map_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change A *ᵥ (Pi.basisFun R I j) = b.equivFun (y j)
  funext i
  simp [Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply, A]

theorem fine20ProjectedIntegerBasis (L : Submodule ℤ_[p] (I → ℤ_[p]))
    (a : ℕ) (cover : ∀ z : I → ℤ_[p], (p : ℤ_[p]) ^ a • z ∈ L)
    (b : Module.Basis I ℤ_[p] L) :
    ∃ (b' : Module.Basis I ℤ_[p] L) (J : Matrix I I ℤ),
      ∀ i j, (b' j).val i = (J i j : ℤ_[p]) := by
  let J : Matrix I I ℤ := Matrix.of fun i j => (((b j).val i).appr (a+1) : ℤ)
  let x := fun j i => (J i j : ℤ_[p])
  have approx (j : I) : ∃ z : I → ℤ_[p], x j - (b j).val = (p : ℤ_[p]) ^ (a+1) • z := by
    have h (i : I) : ∃ z : ℤ_[p], (b j).val i - x j i = (p : ℤ_[p]) ^ (a+1) * z := by
      obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec (a+1) ((b j).val i))
      exact ⟨z, by simpa [x,J] using hz⟩
    choose z hz using h
    refine ⟨-z, ?_⟩
    funext i
    change x j i - (b j).val i = (p : ℤ_[p]) ^ (a+1) * -z i
    rw [mul_neg, ← hz, neg_sub]
  obtain ⟨y,hy,hdet⟩ := actualProjectedDet L (p : ℤ_[p]) a cover b x approx
    PadicInt.toZMod (by simp)
  have hu : IsUnit (Matrix.of (fun i j => b.repr (y j) i)).det := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, hdet]
    exact one_ne_zero
  obtain ⟨b',hb⟩ := fine20BasisOfUnit b y hu
  refine ⟨b',J,?_⟩
  intro i j
  rw [hb]
  exact congrFun (hy j) i

theorem fine20LiftIntegerBasis {M : Type} [AddCommGroup M] [Module ℤ_[p] M]
    (π : M →ₗ[ℤ_[p]] (I → ℤ_[p])) (inj : Function.Injective π)
    (a : ℕ) (cover : ∀ z : I → ℤ_[p], (p : ℤ_[p]) ^ a • z ∈ π.range)
    (b : Module.Basis I ℤ_[p] π.range) :
    ∃ (e : Module.Basis I ℤ_[p] M) (J : Matrix I I ℤ),
      ∀ i j, π (e j) i = (J i j : ℤ_[p]) := by
  obtain ⟨b',J,hJ⟩ := fine20ProjectedIntegerBasis π.range a cover b
  let E := LinearEquiv.ofInjective π inj
  refine ⟨b'.map E.symm,J,?_⟩
  intro i j
  rw [Module.Basis.map_apply]
  change (E (E.symm (b' j))).val i = _
  rw [LinearEquiv.apply_symm_apply]
  exact hJ i j
end Q484.Height
