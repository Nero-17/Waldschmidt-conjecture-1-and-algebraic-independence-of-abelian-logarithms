import Q484Recovery080
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Q484.OneEquation Real
set_option maxHeartbeats 1200000

theorem recovery063_wire {s : ℕ} {U : ℝ} (hs : 0 < s) (hu : 40 ≤ U)
    (hsu : (s : ℝ) ≤ U) (c h : ℝ) :
    let p := fun i => chainPosition s U (stationIndex29 s i)
    let γ := (sqrt (1+4*((U^20)⁻¹)^2)-1)/2
    let u := fun i : ℕ => |(p (i+1)).1 - (p i).1|
    let cost := fun i => u i*c + cartesianLength (p i) (p (i+1))*h
    (∑ i ∈ Finset.range (s+1), u i) = 1 ∧
    (∑ i ∈ Finset.range (s+1), cost i) = (c+h)+2*γ*h ∧
    (∑ i ∈ Finset.range s, cost i) + cost s = (c+h)+2*γ*h ∧
    ∀ overhead w t C : ℝ, overhead + ((c+h)+2*γ*h) ≤ w-t*γ/2+C*U →
      overhead + ∑ i ∈ Finset.range (s+1), cost i ≤ w-t*γ/2+C*U := by
  intro p γ u cost
  obtain ⟨hz,half,_,_,ordered⟩ := stationAbscissa_bounds hs (by linarith : 8 ≤ U) hsu
  have coord (i : ℕ) (hi : i ≤ s) : (p i).1 = stationAbscissa s U i := by
    cases i with
    | zero => simp [p,stationIndex29,chainPosition,hz]
    | succ k =>
      unfold p
      rw [stationIndex29,dif_pos (show k < s by omega)]
      rfl
  have fin : (p (s+1)).1 = 1 := by simp [p,stationIndex29,chainPosition]
  have total : (∑ i ∈ Finset.range (s+1), u i) = 1 := by
    have step (i : ℕ) (hi : i ∈ Finset.range (s+1)) :
        u i = (p (i+1)).1 - (p i).1 := by
      have hi := Finset.mem_range.mp hi
      apply abs_of_nonneg
      apply sub_nonneg.mpr
      by_cases h : i = s
      · subst i
        rw [coord s le_rfl,half,fin]
        norm_num
      rw [coord i (by omega),coord (i+1) (by omega)]
      exact ordered i (by omega)
    rw [Finset.sum_congr rfl step,Finset.sum_range_sub (fun i => (p i).1),fin,
      coord 0 (Nat.zero_le _),hz,sub_zero]
  have len : (∑ i ∈ Finset.range (s+1), cartesianLength (p i) (p (i+1))) = 1+2*γ :=
    (stationActual059 hs hu hsu).2.2.1
  have bill : (∑ i ∈ Finset.range (s+1), cost i) = (c+h)+2*γ*h := by
    unfold cost
    rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,total,len]
    ring
  refine ⟨total,bill,?_,?_⟩
  · rw [← Finset.sum_range_succ]
    exact bill
  · intro overhead w t C bound
    rw [bill]
    exact bound
end Q484.Spectral
