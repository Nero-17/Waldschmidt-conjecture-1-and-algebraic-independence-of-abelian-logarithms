import Q484.JointCrystal.Entry75PeriodBasis

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Module
open scoped TensorProduct
set_option maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency true

variable {F H : Type*} [Field F] [CharZero F] [Algebra F ℂ]
    [AddCommGroup H] [Module ℚ H]
    (E : WeierstrassCurve F) [E.IsElliptic] (a : Basis (Fin 2) F (transportH1 E))
    (b : Basis (Fin 2) ℚ H)
    (P : Matrix (Fin 2) (Fin 2) ℂ)

noncomputable def entry75PeriodBilinear :
    (ℂ ⊗[F] transportH1 E) →ₗ[ℂ] (ℂ ⊗[ℚ] H) →ₗ[ℂ] ℂ :=
  (a.baseChange ℂ).constr ℂ fun i => (b.baseChange ℂ).constr ℂ fun j => P i j

theorem entry75PeriodBilinearMatrix :
    entry75PeriodMatrix E a b (entry75PeriodBilinear E a b P) = P := by
  ext i j
  change entry75PeriodBilinear E a b P ((a.baseChange ℂ) i) ((b.baseChange ℂ) j) = P i j
  rw [entry75PeriodBilinear, Basis.constr_basis, Basis.constr_basis]

private theorem entry75Expand {L V : Type*} [Field L] [Algebra L ℂ]
    [AddCommGroup V] [Module L V] (c : Basis (Fin 2) L V) (v : V) :
    (1 : ℂ) ⊗ₜ[L] v = ∑ i, algebraMap L ℂ (c.repr v i) • ((1 : ℂ) ⊗ₜ[L] c i) := by
  calc
    _ = (1 : ℂ) ⊗ₜ[L] (∑ i, c.repr v i • c i) := by rw [c.sum_repr]
    _ = _ := by
      rw [TensorProduct.tmul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]

theorem entry75PeriodBilinearCompatible (G : Module.End F (transportH1 E)) (u : Module.End ℚ H)
    (h : (LinearMap.toMatrix a a G).transpose.map (algebraMap F ℂ) * P =
      P * (LinearMap.toMatrix b b u).map (algebraMap ℚ ℂ)) :
    ∀ i j, entry75PeriodBilinear E a b P (1 ⊗ₜ[F] G (a i)) (1 ⊗ₜ[ℚ] b j) =
      entry75PeriodBilinear E a b P (1 ⊗ₜ[F] a i) (1 ⊗ₜ[ℚ] u (b j)) := by
  intro i j
  have ev (r s : Fin 2) : entry75PeriodBilinear E a b P (1 ⊗ₜ[F] a r) (1 ⊗ₜ[ℚ] b s) = P r s :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M r s) (entry75PeriodBilinearMatrix E a b P)
  rw [entry75Expand a (G (a i)), entry75Expand b (u (b j))]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, ev]
  have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) h
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply] at hij
  exact hij.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

#print axioms entry75PeriodBilinearMatrix
#print axioms entry75PeriodBilinearCompatible
end Q484.JointCrystal

