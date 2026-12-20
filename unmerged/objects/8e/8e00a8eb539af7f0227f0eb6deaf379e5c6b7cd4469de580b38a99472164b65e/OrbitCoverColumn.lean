import Q484.Height.ColumnLinear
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
theorem orbit_column_point (g : Γ) (x : MOneCoords I (ZMod N)) :
    let y := columnLinear N P Q hQ fixed basis g x
    tower (g • (x.1.val • Q + (basis.symm x.2).val)) =
      x.1.val • q + (basisL.symm y.2).val := by
  intro y
  let d := divisionCocycle N P Q hQ fixed g
  let t := torsionTranslate N g (basis.symm x.2)
  have hy : y.2 = basis (t + x.1.val • d) := by
    unfold y
    rw [columnLinear_apply,column_formula,map_add,map_nsmul]
    simp only [t,d,← Nat.cast_smul_eq_nsmul (ZMod N),ZMod.natCast_zmod_val]
  rw [hy,eqBasis,AddEquiv.symm_apply_apply,← eqQ,← map_nsmul]
  change _ = tower _ + tower _
  rw [← map_add]
  apply congrArg tower
  change g • _ = x.1.val • Q + (g • (basis.symm x.2).val + x.1.val • (g • Q - Q))
  rw [smul_add,smul_comm g,smul_sub]
  abel

theorem orbit_root_coordinate (L : Type) [Field L] [IsAlgClosed L] [Algebra L ℂ]
    (m : ZMod N) :
    algebraMap L ℂ (((canonicalBettiRoot L N (NeZero.ne N)).symm m).val.toMul : L) =
      Complex.exp ((m.val : ℂ) * (2 * Real.pi * Complex.I / N)) := by
  let z : killedBy N (Additive Lˣ) :=
    ⟨Additive.ofMul (canonicalRoot L N (NeZero.ne N) ^ m.val), by
      change (canonicalRoot L N (NeZero.ne N) ^ m.val) ^ N = 1
      rw [← pow_mul,mul_comm,pow_mul,(canonicalRoot_primitive L N (NeZero.ne N)).pow_eq_one,
        one_pow]⟩
  have he : (canonicalBettiRoot L N (NeZero.ne N)).symm m = z := by
    apply (canonicalBettiRoot L N (NeZero.ne N)).injective
    rw [AddEquiv.apply_symm_apply,canonicalBettiRoot_pow L N (NeZero.ne N) z m.val rfl,
      ZMod.natCast_zmod_val]
  rw [he]
  change algebraMap L ℂ ((canonicalRoot L N (NeZero.ne N) ^ m.val : Lˣ) : L) = _
  rw [Units.val_pow_eq_pow_val,map_pow,canonicalRoot_spec,Complex.exp_nat_mul]

end Q484.Height
