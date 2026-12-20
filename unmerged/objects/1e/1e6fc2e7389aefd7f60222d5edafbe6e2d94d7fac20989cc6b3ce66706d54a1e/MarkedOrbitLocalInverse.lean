import Q484.HeightDisk.LongGroupEquiv

namespace Q484.HeightDisk
open PowerSeries
open scoped Classical
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem markedOrbitLocalInverse (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) [E.IsElliptic] (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (log : E.toAffine.Point →+ K) (m : ℕ) (hm : 0 < m)
    (hlog : ∀ P, ‖log (m • P)‖ ≤ ((p:ℝ)^10)⁻¹ ∧
      m • P = longGroupPoint E W T (log (m • P)))
    (z : K) (hz : ‖z‖ ≤ ((p:ℝ)^6)⁻¹) :
    log (longGroupPoint E W T z) = z := by
  let f : parameterDisk p K →+ E.toAffine.Point :=
    { toFun := fun q => longGroupPoint E W T q.val
      map_zero' := longGroupPoint_zero E W T
      map_add' := fun a b => longGroupAdd p E W T h1 h2 h3 h4 h6 hw hflow
        a.val b.val a.property b.property }
  let a : parameterDisk p K := ⟨z, hz⟩
  have hma : ‖m • z‖ ≤ ((p:ℝ)^6)⁻¹ := (m • a).property
  have he : longGroupPoint E W T (m • z) = m • longGroupPoint E W T z :=
    map_nsmul f m a
  obtain ⟨hb, hpoint⟩ := hlog (longGroupPoint E W T z)
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hr : ((p:ℝ)^10)⁻¹ ≤ ((p:ℝ)^6)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1.le (show 6 ≤ 10 by decide))
  have hi := longGroupInj p E W T h1 h2 h3 h4 h6 hw hflow _ _ (hb.trans hr) hma
    (hpoint.symm.trans he.symm)
  rw [map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at hi
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne') hi

#print axioms markedOrbitLocalInverse
end Q484.HeightDisk

