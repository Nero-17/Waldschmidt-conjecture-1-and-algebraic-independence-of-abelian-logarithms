import Q484.Crystal.ExceptionNeroFirstQuotientAction
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.JointCrystal
open scoped Classical
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency true

theorem firstQuotientNatural {L F K D : Type} [Field L] [CharZero L] [Field F] [Field K] [CharZero K]
    [Ring D] [Algebra ℚ D] (ρ : D →ₐ[ℚ] Frame K) (d j : D)
    (ι : L →+* K) (w : L) (a : K) (ha : a ≠ 0)
    (hD : ρ d = !![ι w,0;0,-ι w]) (hJ : ρ j = !![0,a^2;-(a^2)⁻¹,0])
    (i : Fin 4) (σ : F →+* K) (U V : Frame K) (A : Matrix (Fin 2) (Fin 2) F)
    (h : V * ((firstQuotientScale i : F) • A).map σ = ρ (firstQuotientArrow d j i) * U) :
    let M := neroModeMatrix (neroConcreteNormalize (neroConcreteP w))
      (neroConcreteNormalize (neroConcreteQ w))
    V * A.map σ = !![a,0;0,a⁻¹] * ((M i).map ι * (!![a⁻¹,0;0,a] * U)) := by
  intro M
  have hmap : ((firstQuotientScale i : F) • A).map σ =
      (firstQuotientScale i : K) • A.map σ := by
    ext r s
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast]
  have nz : (firstQuotientScale i : K) ≠ 0 := by
    fin_cases i <;> norm_num [firstQuotientScale]
  rw [hmap, Matrix.mul_smul, firstQuotientAction ρ d j ι w a ha hD hJ i,
    Matrix.smul_mul] at h
  have eq := congrArg (fun T : Frame K => (firstQuotientScale i : K)⁻¹ • T) h
  simpa only [inv_smul_smul₀ nz, Matrix.mul_assoc] using eq

#print axioms firstQuotientNatural
end Q484.Crystal.NeroFirstCopy
