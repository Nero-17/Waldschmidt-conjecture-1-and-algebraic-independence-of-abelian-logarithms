import JActualHeightWitness
namespace Q484.AddChange
open Filter Topology
set_option maxHeartbeats 4000000

theorem actualAxisLimit {G : Type*} [AddCommGroup G]
    (V : G → ℝ → Prop) (hex : ∀ z, ∃ t, V z t)
    (D : ℝ) (hD : 0 ≤ D)
    (hdiff : ∀ z u v, V z u → V (z + z) v → |v - 4 * u| ≤ D) :
    ∃ h : G → ℝ, (∀ z, h (z + z) = 4 * h z) ∧
      ∀ z t, V z t → |t - h z| ≤ D / 3 := by
  choose H rep using hex
  let f : G → ℕ → ℝ := fun z n => (1 / 4 : ℝ)^n * H ((2^n : ℕ) • z)
  have step (z : G) (n : ℕ) :
      ‖f z (n+1) - f z n‖ ≤ (1/4 : ℝ)^n * (D/4) := by
    have hz : (2^(n+1) : ℕ) • z = (2^n : ℕ) • z + (2^n : ℕ) • z := by
      rw [pow_succ', mul_smul, two_smul]
    have e : f z (n+1) - f z n = ((1/4 : ℝ)^n / 4) *
        (H ((2^n : ℕ) • z + (2^n : ℕ) • z) - 4 * H ((2^n : ℕ) • z)) := by
      unfold f
      rw [hz, pow_succ]
      ring
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ (1/4 : ℝ)^n / 4 by positivity)]
    refine (mul_le_mul_of_nonneg_left (hdiff ((2^n : ℕ) • z) _ _ (rep _) (rep _))
      (show 0 ≤ (1/4 : ℝ)^n / 4 by positivity)).trans ?_
    exact le_of_eq (by ring)
  have geom : HasSum (fun n : ℕ => (1/4 : ℝ)^n * (D/4)) (D/3) := by
    have g := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/4 by norm_num)
      (show (1:ℝ)/4 < 1 by norm_num)).mul_right (D/4)
    convert g using 1
    ring
  have summ (z : G) : Summable (fun n => f z (n+1) - f z n) :=
    Summable.of_norm_bounded geom.summable (step z)
  let h : G → ℝ := fun z => (∑' n : ℕ, (f z (n+1) - f z n)) + H z
  have lim (z : G) : Tendsto (f z) atTop (𝓝 (h z)) := by
    have ht := (summ z).hasSum.tendsto_sum_nat.add_const (H z)
    have init : f z 0 = H z := by simp [f]
    simpa only [Finset.sum_range_sub, init, sub_add_cancel, h] using ht
  have doubling (z : G) : h (z+z) = 4 * h z := by
    have shift := (lim z).comp (tendsto_add_atTop_nat 1)
    have e : f (z+z) = fun n => 4 * f z (n+1) := by
      funext n
      have hz : (2^(n+1) : ℕ) • z = (2^n : ℕ) • z + (2^n : ℕ) • z := by
        rw [pow_succ', mul_smul, two_smul]
      unfold f
      rw [hz, smul_add, pow_succ]
      ring
    apply tendsto_nhds_unique (lim (z+z))
    rw [e]
    exact shift.const_mul 4
  have close (z : G) : |H z - h z| ≤ D/3 := by
    have le := (summ z).norm.tsum_le_tsum (step z) geom.summable
    rw [geom.tsum_eq] at le
    unfold h
    rw [show H z - ((∑' n : ℕ, (f z (n+1) - f z n)) + H z) =
      -(∑' n : ℕ, (f z (n+1) - f z n)) by ring, abs_neg, ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm (summ z).norm).trans le
  refine ⟨h, doubling, ?_⟩
  intro z t ht
  have b := abs_le.mp (close (z+z))
  rw [doubling] at b
  have c := abs_le.mp (hdiff z t _ ht (rep _))
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end Q484.AddChange
