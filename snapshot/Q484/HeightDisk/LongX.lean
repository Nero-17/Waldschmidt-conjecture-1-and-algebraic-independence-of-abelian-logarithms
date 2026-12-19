import Q484.HeightDisk.UnitOps
import Q484.HeightDisk.LongSeries

namespace Q484.HeightDisk
open PowerSeries
variable {K : Type} [NormedField K] [IsUltrametricDist K]
set_option maxHeartbeats 1100000

private theorem first_mul (U V : PowerSeries K) (hu : constantCoeff U = 1)
    (hv : constantCoeff V = 1) : coeff 1 (U*V) = coeff 1 U + coeff 1 V := by
  have h : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by
    ext ⟨a,b⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [coeff_mul,h]
  simp [coeff_zero_eq_constantCoeff_apply,hu,hv,add_comm]

noncomputable def longX (A T : PowerSeries K) (b₂ : K) : PowerSeries K :=
  T⁻¹ * T⁻¹ * longSeries A T + X^2 * C (b₂ / 12)

theorem longX_bound (A T : PowerSeries K) (b₂ : K) (p : ℝ) (hp : 1 ≤ p)
    (hA : constantCoeff A = 1) (ha : ∀ n, ‖coeff n A‖ ≤ 1)
    (ht : UnitBound p T) (h1 : coeff 1 A = 2 * coeff 1 T)
    (hb : ‖b₂ / 12‖ ≤ p^2) :
    UnitBound p (longX A T b₂) ∧ coeff 1 (longX A T b₂) = 0 := by
  have hi := ht.inv hp
  have hl : UnitBound p (longSeries A T) := by
    refine ⟨?_,longSeries_bound A T p hp ha ht.2⟩
    rw [← coeff_zero_eq_constantCoeff_apply, longSeries_zero, coeff_zero_eq_constantCoeff_apply,hA]
  have hu := hi.mul hi hp
  have hv := hu.mul hl hp
  have hinv : coeff 1 T + coeff 1 T⁻¹ = 0 := by
    rw [← first_mul T T⁻¹ ht.1 hi.1, PowerSeries.mul_inv_cancel T (by rw [ht.1]; exact one_ne_zero)]
    simp
  unfold longX
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [map_add,hv.1]
    simp
  · intro n
    rw [map_add]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    refine max_le (hv.2 n) ?_
    rw [coeff_mul_C,coeff_X_pow]
    split_ifs with h
    · subst n
      simpa using hb
    · simp [pow_nonneg (zero_le_one.trans hp)]
  · have ht0 : coeff 0 T = 1 := by rw [coeff_zero_eq_constantCoeff_apply,ht.1]
    rw [map_add, coeff_mul_C, coeff_X_pow, first_mul _ _ hu.1 hl.1,
      first_mul _ _ hi.1 hi.1, longSeries_one A T ht0, h1]
    have he : coeff 1 T⁻¹ = -coeff 1 T := eq_neg_of_add_eq_zero_right hinv
    simp [he]
    ring

#print axioms longX_bound
end Q484.HeightDisk
