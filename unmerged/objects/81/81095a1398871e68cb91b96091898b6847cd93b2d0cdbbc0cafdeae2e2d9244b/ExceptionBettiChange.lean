import Q484.Crystal.Quaternion

namespace Q484.Crystal
variable {k K ι : Type*} [Field k] [Field K] [Algebra k K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

/-- Two algebraic Betti realizations of the same spanning action differ
by a matrix over the base up to a nonzero scalar. -/
theorem exceptionBettiChange (k : Type*) [Field k] [Algebra k K]
    (A U V : ι → M₂) (spanA : Submodule.span K (Set.range A) = ⊤)
    (C D : M₂) (hc : C.det ≠ 0) (hd : D.det ≠ 0)
    (hu : ∀ d i j, U d i j ∈ Set.range (algebraMap k K))
    (hv : ∀ d i j, V d i j ∈ Set.range (algebraMap k K))
    (hC : ∀ d, C * A d = U d * C) (hD : ∀ d, D * A d = V d * D) :
    ∃ c : K, c ≠ 0 ∧ ∃ Y : M₂, Y.det ≠ 0 ∧
      (∀ i j, Y i j ∈ Set.range (algebraMap k K)) ∧ Y * C = c • D := by
  let X := D * C⁻¹
  have xc : X * C = D := by
    unfold X
    rw [mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hc), mul_one]
  have hx (d : ι) : X * U d = V d * X := by
    have t : X * U d * C = V d * X * C := by
      rw [mul_assoc, ← hC, ← mul_assoc, xc, hD, mul_assoc, xc]
    have eq := congrArg (fun Z : M₂ => Z * C⁻¹) t
    simpa only [mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hc),
      mul_one] using eq
  have nz : ∃ i j, X i j ≠ 0 := by
    by_contra! h
    have e : X = 0 := by ext i j; exact h i j
    rw [e, zero_mul] at xc
    exact hd (by rw [← xc]; simp)
  obtain ⟨i,j,hij⟩ := nz
  have sep : ∃ f : K →ₗ[k] k, f (X i j) ≠ 0 := by
    let b := Module.Free.chooseBasis k K
    by_contra! h
    apply hij
    apply b.repr.injective
    rw [map_zero]
    ext l
    exact h (b.coord l)
  obtain ⟨f,hf⟩ := sep
  let Y := (X.map f).map (algebraMap k K)
  have hy (d : ι) : Y * U d = V d * Y := by
    have left (x : K) (r s : Fin 2) :
        algebraMap k K (f (x * U d r s)) = algebraMap k K (f x) * U d r s := by
      obtain ⟨a,ha⟩ := hu d r s
      rw [← ha, mul_comm x, ← Algebra.smul_def, map_smul, smul_eq_mul, map_mul, mul_comm]
    have right (x : K) (r s : Fin 2) :
        algebraMap k K (f (V d r s * x)) = V d r s * algebraMap k K (f x) := by
      obtain ⟨a,ha⟩ := hv d r s
      rw [← ha, ← Algebra.smul_def, map_smul, smul_eq_mul, map_mul]
    ext r s
    have e := congrArg (fun Z : M₂ => algebraMap k K (f (Z r s))) (hx d)
    simpa only [Y, Matrix.mul_apply, Matrix.map_apply, map_sum, left, right] using e
  obtain ⟨c,he⟩ := quaternion_intertwiner_scalar A V spanA (Y*C) D
    (isUnit_iff_ne_zero.mpr hd) (fun d => by rw [mul_assoc,hC,← mul_assoc,hy,mul_assoc]) hD
  have cn : c ≠ 0 := by
    intro e
    rw [e,zero_smul] at he
    have z : Y = 0 := by
      simpa only [mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hc),
        mul_one,zero_mul] using congrArg (fun Z : M₂ => Z * C⁻¹) he
    apply hf
    apply (algebraMap k K).injective
    rw [map_zero]
    exact congrArg (fun Z : M₂ => Z i j) z
  refine ⟨c,cn,Y,?_,fun r s => ⟨f (X r s),rfl⟩,he⟩
  have det := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_smul] at det
  intro h
  rw [h, zero_mul] at det
  exact (mul_ne_zero (pow_ne_zero _ cn) hd) det.symm

#print axioms exceptionBettiChange
end Q484.Crystal
