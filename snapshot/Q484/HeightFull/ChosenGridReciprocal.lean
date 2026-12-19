import Q484.HeightFull.GridTargetModel
namespace Q484.Height
open Q484.Crystal Q484.HeightDisk SigmaPeriods WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2200000
variable {D K L : Type} [Field D] [Field K] [CharZero K] [DecidableEq K] [Algebra D K]
    [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]

theorem chosenReciprocalSmall (p : ℕ) [hp : Fact p.Prime] (g : K →+* L) (x : K)
    (hx : (p:ℝ)^12 ≤ ‖g x‖) :
    ‖g (x⁻¹)‖ * (p:ℝ)^6 < 1 ∧ g (x⁻¹) ≠ 0 := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have h : (p:ℝ)^6 < ‖g x‖ := (pow_lt_pow_right₀ hp1 (by decide : 6 < 12)).trans_le hx
  have hpos : 0 < ‖g x‖ := lt_trans (by positivity) h
  rw [map_inv₀,norm_inv,inv_mul_lt_iff₀ hpos,mul_one]
  exact ⟨h,inv_ne_zero (norm_pos_iff.mp hpos)⟩

theorem chosenGridReciprocal
    (C₀ : WeierstrassCurve.Affine D) [(C₀.baseChange K).IsElliptic]
    (M : WeierstrassCurve K) [M.IsElliptic] (g : K →+* L)
    (h1 : (C₀.baseChange K).a₁ = 0) (h2 : (C₀.baseChange K).a₂ = 0)
    (h3 : (C₀.baseChange K).a₃ = 0) (h4 : (C₀.baseChange K).a₄ = -M.c₄/48)
    (h6 : (C₀.baseChange K).a₆ = -M.c₆/864)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (a1 : ‖g M.a₁‖ ≤ 1) (a2 : ‖g M.a₂‖ ≤ 1)
    (Q : Point (C₀.baseChange K))
    (large : (p:ℝ)^12 ≤ ‖affineCoords (M.map g).toAffine
      (jetPointMap M g ((gridModelEquiv M.toAffine (C₀.baseChange K) h1 h2 h3 h4 h6).symm Q)) false‖) :
    ‖g ((gridAffineX C₀ Q)⁻¹)‖ * (p:ℝ)^6 < 1 ∧ g ((gridAffineX C₀ Q)⁻¹) ≠ 0 :=
  chosenReciprocalSmall p g _ ((gridTargetThreshold C₀ M g h1 h2 h3 h4 h6 p a1 a2 Q).mpr large)
#print axioms chosenReciprocalSmall
#print axioms chosenGridReciprocal
end Q484.Height
