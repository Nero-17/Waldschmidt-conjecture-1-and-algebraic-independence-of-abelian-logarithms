import Q484.Crystal.ExceptionNeroQuatNorm
import Q484.Crystal.ExceptionNeroActualQuat
import Q484.Crystal.EndDimension

namespace Q484.Crystal.NeroFirstCopy
open scoped TensorProduct

theorem quatLower23 {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] [Nontrivial D]
    (w j : D) (hw : w^2 = -3) (hj : j^2 = -1) (ha : j*w = -(w*j)) :
    4 ≤ Module.finrank ℚ D := by
  let f : (ℚ × ℚ × ℚ × ℚ) →ₗ[ℚ] D :=
    { toFun := fun t => t.1 • (1:D) + t.2.1 • w + t.2.2.1 • j + t.2.2.2 • (w*j)
      map_add' := by
        intro s t
        change (s.1+t.1) • (1:D) + (s.2.1+t.2.1) • w +
          (s.2.2.1+t.2.2.1) • j + (s.2.2.2+t.2.2.2) • (w*j) = _
        simp only [add_smul]
        abel
      map_smul' := by
        intro r t
        change (r*t.1) • (1:D) + (r*t.2.1) • w + (r*t.2.2.1) • j +
          (r*t.2.2.2) • (w*j) = r • (t.1 • (1:D) + t.2.1 • w +
            t.2.2.1 • j + t.2.2.2 • (w*j))
        simp only [smul_add, smul_smul] }
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨a,b,c,d⟩ h
    change a • (1:D) + b • w + c • j + d • (w*j) = 0 at h
    have hn := quatNorm w j hw hj ha a b c d
    rw [h, zero_mul] at hn
    have hz := (smul_eq_zero.mp hn.symm).resolve_right (one_ne_zero : (1:D) ≠ 0)
    have ha' : a = 0 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hb' : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]
    have hc' : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]
    have hd' : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    subst a
    subst b
    subst c
    subst d
    rfl
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_prod] using h

theorem actualDim23 {L D : Type} [Field L] [DecidableEq L] [IsAlgClosed L]
    [Infinite L] [CharP L 3] [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] [Nontrivial D]
    (W : WeierstrassCurve L) [W.IsElliptic] (hW : W = ⟨0,0,0,-1,0⟩)
    (i : L) (hi : i ^ 2 = -1) (inclD : traceEndRing W.toAffine →+* D)
    (upper : Module.finrank ℚ D ≤ 4) : Module.finrank ℚ D = 4 := by
  obtain ⟨hw,hj,ha⟩ := actualQuat W hW i hi inclD
  exact le_antisymm upper (quatLower23 (2 * inclD (specialN7ZetaEnd W hW) + 1)
    (inclD (specialN7JEnd W hW i hi)) hw hj ha)

theorem baseChangeUpper23 {D F : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    [Field F] [Algebra ℚ F]
    (ρ : (F ⊗[ℚ] D) →ₗ[F] Matrix (Fin 2) (Fin 2) F) (hρ : Function.Injective ρ) :
    Module.finrank ℚ D ≤ 4 := by
  have he : Module.finrank F (F ⊗[ℚ] D) = Module.finrank ℚ D := Module.finrank_baseChange
  rw [← he]
  refine (LinearMap.finrank_le_finrank_of_injective hρ).trans ?_
  simp [Module.finrank_matrix]

#print axioms quatLower23
#print axioms actualDim23
#print axioms baseChangeUpper23
end Q484.Crystal.NeroFirstCopy
