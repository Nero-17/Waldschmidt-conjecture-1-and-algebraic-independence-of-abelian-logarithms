import JActualAppStationBounds
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Q484.OneEquation Real

theorem actualHorizontalCharge29 (p : ℕ → ℝ × ℝ) (s : ℕ) (U c h : ℝ)
    (hs : 0 < s) (hsU : (s:ℝ) ≤ U) (hU : 2 ≤ U) (hc : 0 < c) (hh : 0 < h)
    (line : ∀ i ≤ s, p i = (stationAbscissa29 s U i, 2*(U^20)⁻¹*stationAbscissa29 s U i))
    (finish : p (s+1) = (1,0)) :
    let γ := (sqrt (1+4*((U^20)⁻¹)^2)-1)/2
    let u := fun i => |(p i).1-(p (i+1)).1|
    (∑ i ∈ Finset.range (s+1), u i) = 1 ∧
    (∑ i ∈ Finset.range (s+1),
      (u i*logb 2 c + cartesianLength (p i) (p (i+1))*logb 2 h)) =
      logb 2 (c*h) + 2*γ*logb 2 h := by
  intro γ u
  have hu : 0 < U := by linarith
  have hor (i : ℕ) (hi : i ∈ Finset.range (s+1)) :
      u i = (p (i+1)).1 - (p i).1 := by
    unfold u
    rw [abs_sub_comm, abs_of_nonneg]
    have hi' := Finset.mem_range.mp hi
    by_cases hi0 : i = s
    · subst i
      rw [finish, line s le_rfl]
      norm_num [stationAbscissa29, hs.ne']
    · rw [line (i+1) (by omega), line i (by omega)]
      exact (show 0 ≤ (U^4)⁻¹ by positivity).trans (stationSpacing29 s U hs hsU hU i (by omega))
  have hsum : ∑ i ∈ Finset.range (s+1), u i = 1 := by
    rw [Finset.sum_congr rfl hor, Finset.sum_range_sub (fun i => (p i).1), finish,
      line 0 (Nat.zero_le _)]
    simp [stationAbscissa29]
  refine ⟨hsum, ?_⟩
  have total := (actualStationBounds29 p s U hs hsU hU line finish).2.2
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsum, total]
  unfold logb γ
  rw [log_mul hc.ne' hh.ne']
  ring

#print axioms actualHorizontalCharge29
end Q484.Spectral
