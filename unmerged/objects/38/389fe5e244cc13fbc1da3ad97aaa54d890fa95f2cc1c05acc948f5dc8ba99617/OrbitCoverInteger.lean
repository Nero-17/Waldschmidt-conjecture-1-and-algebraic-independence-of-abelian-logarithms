import Q484.HeightFull.OrbitCoverColumn
import Q484.HeightFull.OrbitCoverCenterLines
import Q484.Height.RootReduction

namespace Q484.Height
variable {I E T Γ : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup T]
  [Group Γ] [DistribMulAction Γ E] (N : ℕ) [NeZero N] (P Q : E) (hQ : N • Q = P)
  (fixed : ∀ g : Γ, g • P = P)
  (basis : killedBy N E ≃+ TorsionCoords I N)
  (tower : E →+ T) (q : T) (basisL : killedBy N T ≃+ TorsionCoords I N)
  (eqQ : tower Q = q)
  (eqBasis : ∀ z, basis z = basisL (torsionProjection N tower z))

include eqQ eqBasis in
theorem orbit_column_integer (g : Γ) (x : MOneCoords I (ZMod N)) (a : ℤ) (ha : x.1 = (a : ZMod N)) :
    let y := columnLinear N P Q hQ fixed basis g x
    tower (g • (a • Q + (basis.symm x.2).val)) =
      a • q + (basisL.symm y.2).val := by
  intro y
  let d := divisionCocycle N P Q hQ fixed g
  let t := torsionTranslate N g (basis.symm x.2)
  have hy : y.2 = basis (t + a • d) := by
    unfold y
    rw [columnLinear_apply,column_formula,map_add,map_zsmul]
    rw [ha,Int.cast_smul_eq_zsmul]
  rw [hy,eqBasis,AddEquiv.symm_apply_apply,← eqQ,← map_zsmul]
  change _ = tower _ + tower _
  rw [← map_add]
  apply congrArg tower
  change g • _ = a • Q + (g • (basis.symm x.2).val + a • (g • Q - Q))
  rw [smul_add,smul_comm g,smul_sub]
  abel


theorem orbit_root_lift (L : Type) [Field L] [IsAlgClosed L] [Algebra L ℂ] (a : ℤ) :
    algebraMap L ℂ (((canonicalBettiRoot L N (NeZero.ne N)).symm (a : ZMod N)).val.toMul : L) =
      Complex.exp ((a : ℂ) * (2 * Real.pi * Complex.I / N)) := by
  have h := orbit_root_coordinate N L (1 : ZMod N)
  have h₁ : algebraMap L ℂ (((canonicalBettiRoot L N (NeZero.ne N)).symm 1).val.toMul : L) =
      Complex.exp (2 * Real.pi * Complex.I / N) := by
    let z : killedBy N (Additive Lˣ) :=
      ⟨Additive.ofMul (canonicalRoot L N (NeZero.ne N)),
        (canonicalRoot_primitive L N (NeZero.ne N)).pow_eq_one⟩
    have he : (canonicalBettiRoot L N (NeZero.ne N)).symm 1 = z := by
      apply (canonicalBettiRoot L N (NeZero.ne N)).injective
      rw [AddEquiv.apply_symm_apply,canonicalBettiRoot_pow L N (NeZero.ne N) z 1 (pow_one _).symm,
        Nat.cast_one]
    rw [he]
    exact canonicalRoot_spec L N (NeZero.ne N)
  rw [show (a : ZMod N) = a • (1 : ZMod N) by simp,map_zsmul]
  change algebraMap L ℂ (((canonicalBettiRoot L N (NeZero.ne N)).symm 1).val.toMul ^ a : Lˣ) = _
  rw [Units.val_zpow_eq_zpow_val,map_zpow₀,h₁,Complex.exp_int_mul]

end Q484.Height
