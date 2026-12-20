import Q484.HeightDisk.FlowIsometry
import Q484.HeightDisk.ChartOnto

namespace Q484.HeightDisk
open Q484.HeightGrid

theorem flowOnto {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {p : ℝ} {T : PowerSeries K} {target : K}
    (hp : 1 < p) (ht : UnitBound p T) (htarget : ‖target‖ ≤ (p^6)⁻¹) :
    ∃! q : K, ‖q‖ ≤ (p^6)⁻¹ ∧ q*hValue T q = target := by
  have hp0 := zero_lt_one.trans hp
  have hc : (p^5)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp (by decide))
  obtain ⟨q,hq,he⟩ := chart_onto (fun x : K => x*hValue T x) (by simp)
    (r := (p^6)⁻¹) (c := (p^5)⁻¹) (by positivity) (by positivity) hc
    (fun _ _ hx hy => flowRemainder hp ht hx hy) target htarget
  refine ⟨q, ⟨hq, he⟩, ?_⟩
  rintro r ⟨hr,hr'⟩
  have h := flowIsometry hp ht hr hq
  change q*hValue T q = target at he
  rw [hr', he, sub_self, norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp h.symm)

#print axioms flowOnto
end Q484.HeightDisk
