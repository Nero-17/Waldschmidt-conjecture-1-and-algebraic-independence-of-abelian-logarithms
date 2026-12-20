import Q484.HeightComplex.GridNodeMass
namespace Q484.Signed.Direct
open Q484.Smooth Q484.HeightGrid MvPolynomial
variable {F V : Type} [Field F] [CharZero F]
theorem signed_psi_transport_mass (σ : F →ₐ[ℚ] ℂ) (Q : MvPolynomial V F) (l : V →₀ ℕ) (a : F)
    {den b₀ : ℕ} {cost B : ℝ} (hd : 0 < den) (hb : ‖σ a‖ ≤ B)
    (h : Real.log (max 1 (simplexMass (MvPolynomial.map σ.toRingHom (C (den:F)*Q)))) ≤
      Real.log b₀ + Real.log (max 1 (simplexMass (MvPolynomial.map σ.toRingHom (monomial l a)))) + 2*cost) :
    nodeMass σ 1 Q ≤ Real.exp (Real.log b₀ + Real.log (max 1 B) + 2*cost) := by
  have hm : simplexMass (MvPolynomial.map σ.toRingHom (monomial l a)) ≤ B := by
    rw [map_monomial]
    exact (simplexMass_monomial _ _).trans hb
  have hq : nodeMass σ 1 (C (den:F)*Q) ≤ Real.exp (Real.log b₀ + Real.log (max 1 B) + 2*cost) := by
    rw [gridNodeSimplex]
    refine (le_max_right (1:ℝ) _).trans ((Real.le_exp_iff_log_le (by positivity)).mpr ?_)
    exact h.trans (add_le_add (add_le_add le_rfl (Real.log_le_log (by positivity) (max_le_max le_rfl hm))) le_rfl)
  have heq : C ((den:F)⁻¹) * (C (den:F)*Q) = Q := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (by exact_mod_cast hd.ne'),map_one,one_mul]
  have hinv : ‖σ ((den:F)⁻¹)‖ ≤ 1 := by
    rw [map_inv₀,map_natCast,norm_inv,Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  calc
    nodeMass σ 1 Q = nodeMass σ 1 (C ((den:F)⁻¹) * (C (den:F)*Q)) := congrArg (nodeMass σ 1) heq.symm
    _ ≤ _ := (gridNodeMul σ _ _).trans ((mul_le_of_le_one_left (nodeMass_pos₀ _ _ _)
      ((gridNodeConst _ _).trans hinv)).trans hq)
#print axioms signed_psi_transport_mass
end Q484.Signed.Direct
