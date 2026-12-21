import Q484.CrystalFull.JetModelInterpolateBall

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem jetModelBall_isUnit_iff (x : traceTransportBall K) :
    IsUnit x ↔ ‖(x : K)‖ = 1 := by
  refine ⟨fun hx => ?_, jetModelInterpolate_unit x⟩
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
  have h := mul_le_of_le_one_right (norm_nonneg (x : K))
    (show ‖(y : K)‖ ≤ 1 from y.property)
  have hxy : (x : K) * (y : K) = 1 := congrArg (traceTransportBall K).subtype hy
  rw [← norm_mul, hxy, norm_one] at h
  exact le_antisymm x.property h

instance jetModelBall_isLocalRing : IsLocalRing (traceTransportBall K) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  have h := IsUltrametricDist.norm_add_le_max (x : K) (1 - (x : K))
  rw [add_sub_cancel, norm_one] at h
  rcases le_max_iff.mp h with hx | hx
  · exact Or.inl (jetModelInterpolate_unit x (le_antisymm x.property hx))
  · exact Or.inr (jetModelInterpolate_unit (1 - x) (le_antisymm (1 - x).property hx))

theorem jetModelBall_mem_maximalIdeal (x : traceTransportBall K) :
    x ∈ maximalIdeal (traceTransportBall K) ↔ ‖(x : K)‖ < 1 := by
  change ¬ IsUnit x ↔ _
  rw [jetModelBall_isUnit_iff]
  exact ⟨fun h => lt_of_le_of_ne x.property h, ne_of_lt⟩

theorem jetModelBall_residue_zero_iff (x : traceTransportBall K) :
    residue (traceTransportBall K) x = 0 ↔ ‖(x : K)‖ < 1 := by
  rw [residue_eq_zero_iff, jetModelBall_mem_maximalIdeal]

theorem jetModelBall_residue_eq_iff (x y : traceTransportBall K) :
    residue (traceTransportBall K) x = residue (traceTransportBall K) y ↔
      ‖(x : K) - (y : K)‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, jetModelBall_residue_zero_iff]
  rfl

theorem jetModelBall_localUnit (x : traceTransportBall K) :
    residue (traceTransportBall K) x ≠ 0 → IsUnit x :=
  (residue_ne_zero_iff_isUnit x).mp

end Q484.CrystalFull
