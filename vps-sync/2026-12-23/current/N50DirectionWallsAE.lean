import Q484.Spectral.PlanarDirectionFlux
import Q484.Spectral.DirectionChamber

namespace Q484.Spectral
open MeasureTheory Real Q484.Tensor
open scoped Classical

private theorem n50_no_two_angles (v : ℝ × ℝ) (hv : v ≠ 0)
    {a b : ℝ} (ha : a ∈ Set.Ioc 0 π) (hb : b ∈ Set.Ioc 0 π)
    (za : proj a v = 0) (zb : proj b v = 0) (hab : a < b) : False := by
  have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab)
    (show b - a < π by linarith [ha.1, hb.2])
  unfold proj at za zb
  apply hv
  apply Prod.ext
  · change v.1 = 0
    apply (mul_eq_zero.mp (show v.1 * sin (b - a) = 0 by
      rw [Real.sin_sub]
      linear_combination sin b * za - sin a * zb)).resolve_right hs.ne'
  · change v.2 = 0
    apply (mul_eq_zero.mp (show v.2 * sin (b - a) = 0 by
      rw [Real.sin_sub]
      linear_combination cos a * zb - cos b * za)).resolve_right hs.ne'

theorem n50_wall_ae (v : ℝ × ℝ) (hv : v ≠ 0) :
    ∀ᵐ d ∂directionMeasure, direction d v ≠ 0 := by
  have hz : Set.Subsingleton {a : ℝ | a ∈ Set.Ioc 0 π ∧ proj a v = 0} := by
    intro a ha b hb
    rcases lt_trichotomy a b with h|h|h
    · exact (n50_no_two_angles v hv ha.1 hb.1 ha.2 hb.2 h).elim
    · exact h
    · exact (n50_no_two_angles v hv hb.1 ha.1 hb.2 ha.2 h).elim
  have hp : ∀ᵐ a ∂volume.restrict (Set.Ioc 0 π), proj a v ≠ 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
    simpa only [not_forall, not_not, exists_prop] using hz.countable.measure_zero volume
  have branch (b : Bool) : ∀ᵐ d ∂directionBranch b, direction d v ≠ 0 := by
    unfold directionBranch
    have hm : Measurable (fun a : ℝ => (b,a)) := by fun_prop
    refine (ae_map_iff hm.aemeasurable ((direction_measurable v)
      (measurableSet_singleton (0 : ℝ)).compl)).2 ?_
    cases b <;> simpa using hp
  exact Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨branch true, branch false⟩) _

theorem n50_directionWalls_ae {r : ℕ} (x : Fin r → ℝ × ℝ) (hx : Function.Injective x) :
    ∀ᵐ d ∂directionMeasure, (∀ v ∈ directionWalls x, direction d v ≠ 0) ∧
      Function.Injective (fun j => direction d (x j)) := by
  have hw : ∀ᵐ d ∂directionMeasure, ∀ v ∈ (↑(directionWalls x) : Set (ℝ × ℝ)),
      direction d v ≠ 0 :=
    (ae_ball_iff (directionWalls x).countable_toSet).2 fun v hv =>
      n50_wall_ae v (directionWalls_ne_zero x hx v hv)
  exact hw.mono fun d hd => ⟨hd, directionProjection_injective x (direction d) hd⟩

end Q484.Spectral
