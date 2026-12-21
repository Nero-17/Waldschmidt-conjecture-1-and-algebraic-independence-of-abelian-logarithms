import Ball

namespace Q484.Refs25
open NumberField Module Q484.Local
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem distinguishedDiscWeight (w₀ : InfinitePlace K) (r : InfinitePlace K → ℝ)
    (R : ℝ) (hr : ∀ w, w ≠ w₀ → r w = R) :
    (∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) =
      (w₀.mult : ℝ) / finrank ℚ K * Real.log (r w₀) +
      (∑ w ∈ Finset.univ.erase w₀, (w.mult : ℝ) / finrank ℚ K) * Real.log R := by
  rw [← Finset.add_sum_erase Finset.univ
    (fun w : InfinitePlace K => (w.mult : ℝ) / finrank ℚ K * Real.log (r w))
    (Finset.mem_univ w₀), Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro w hw
  rw [hr w (Finset.mem_erase.mp hw).1]

theorem distinguishedDiscMultiplier (h : FanWan52)
    (w₀ : InfinitePlace K) (s : Finset (FinitePlace K))
    (radius : FinitePlace K → ℝ) (r : InfinitePlace K → ℝ) (R : ℝ)
    (hr : ∀ w, w ≠ w₀ → r w = R) (hp : ∀ w, 0 < r w)
    (hv : ∀ v ∈ s, ∃ b : K, b ≠ 0 ∧ v b = radius v)
    (ht : ballThreshold K ≤
      (w₀.mult : ℝ) / finrank ℚ K * Real.log (r w₀) +
      (∑ w ∈ Finset.univ.erase w₀, (w.mult : ℝ) / finrank ℚ K) * Real.log R +
      ∑ v ∈ s, Real.log (radius v) / finrank ℚ K) :
    ∃ x : K, (∀ v ∉ s, v x ≤ 1) ∧ (∀ v ∈ s, v x ≤ radius v) ∧
      ‖w₀.embedding x - (1 / 2 : ℂ)‖ ≤ r w₀ ∧
      ∀ w : InfinitePlace K, w ≠ w₀ → ‖w.embedding x‖ ≤ R := by
  obtain ⟨x,hout,hin,hw⟩ := h K s (fun _ => 0) radius
    (fun w => if w = w₀ then (1 / 2 : ℂ) else 0) r hv
    (by intro w _; split <;> norm_num) hp
    (by rw [distinguishedDiscWeight w₀ r R hr]; exact ht)
  refine ⟨x,hout,by simpa using hin,by simpa using hw w₀,?_⟩
  intro w hne
  simpa [hne, hr w hne] using hw w

end Q484.Refs25
