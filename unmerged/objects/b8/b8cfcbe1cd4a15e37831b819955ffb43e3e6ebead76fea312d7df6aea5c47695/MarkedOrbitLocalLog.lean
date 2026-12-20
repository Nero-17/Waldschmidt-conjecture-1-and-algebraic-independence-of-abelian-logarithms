import Q484.HeightDisk.LongGroupAdd
import Q484.HeightDisk.GroupInj
namespace Q484.HeightDisk
open scoped Classical
open PowerSeries Q484.HeightGrid
set_option maxHeartbeats 2200000

theorem markedOrbitLocalLog (p : ℕ) [hp : Fact p.Prime]
    (E : WeierstrassCurve ℚ_[p]) [E.IsElliptic] (W T : PowerSeries ℚ_[p])
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (m : ℕ) (hm : 0 < m) (q : E.toAffine.Point → ℚ_[p])
    (hq : ∀ M : ℕ, m ∣ M → ∀ P : E.toAffine.Point,
      ‖q (M • P)‖ ≤ ((p:ℝ)^10)⁻¹ ∧ M • P = longGroupPoint E W T (q (M • P))) :
    ∃ log : E.toAffine.Point →+ ℚ_[p],
      (∀ P, log P = q (m • P) / (m:ℚ_[p])) ∧
      ∀ M : ℕ, m ∣ M → ∀ P : E.toAffine.Point, log (M • P) = q (M • P) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have small (P : E.toAffine.Point) : ‖q (m • P)‖ ≤ ((p:ℝ)^6)⁻¹ :=
    (hq m (dvd_refl m) P).1.trans (inv_anti₀ (by positivity : 0 < (p:ℝ)^6)
      (pow_le_pow_right₀ hp1.le (by decide : 6 ≤ 10)))

  have add (P Q : E.toAffine.Point) : q (m • (P+Q)) = q (m • P) + q (m • Q) := by
    apply longGroupInj p E W T h1 h2 h3 h4 h6 hw hflow _ _ (small _)
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (small P) (small Q)))
    rw [longGroupAdd p E W T h1 h2 h3 h4 h6 hw hflow _ _ (small P) (small Q),
      ← (hq m (dvd_refl m) (P+Q)).2, ← (hq m (dvd_refl m) P).2,
      ← (hq m (dvd_refl m) Q).2]
    exact smul_add m P Q
  let log : E.toAffine.Point →+ ℚ_[p] :=
    { toFun := fun P => q (m • P) / (m:ℚ_[p])
      map_zero' := by
        have h := add 0 0
        rw [zero_add] at h
        rw [show q (m • (0 : E.toAffine.Point)) = 0 from (add_left_cancel (h.symm.trans (add_zero _).symm)), zero_div]
      map_add' := fun P Q => by rw [add P Q, add_div] }
  refine ⟨log, fun _ => rfl, ?_⟩
  rintro M ⟨a,rfl⟩ P
  rw [mul_smul, map_nsmul, nsmul_eq_mul]
  change (m:ℚ_[p]) * (q (m • (a • P)) / (m:ℚ_[p])) = _
  exact mul_div_cancel₀ _ (by exact_mod_cast hm.ne')

#print axioms markedOrbitLocalLog
end Q484.HeightDisk
