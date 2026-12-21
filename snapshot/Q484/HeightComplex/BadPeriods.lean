import Q484.HeightComplex.BadRows

namespace Q484.Height
open scoped Classical

private theorem short_period_list {N : ℕ} (hn : 0 < N) (x r : ℝ) (hr : 0 ≤ r) :
    ∃ s : Finset (Fin N), (s.card : ℝ) ≤ (2*r + (N : ℝ)⁻¹) * N ∧
      ∀ i : Fin N, |(i.val : ℝ) / N - x| ≤ r → i ∈ s := by
  let s := Finset.univ.filter fun i : Fin N => |(i.val : ℝ) / N - x| ≤ r
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  refine ⟨s, ?_, fun i h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  rw [add_mul, inv_mul_cancel₀ hn'.ne']
  by_cases hs : s.Nonempty
  · let i := s.min' hs
    have hi := (abs_le.mp (Finset.mem_filter.mp (show i ∈ s from Finset.min'_mem s hs)).2).1
    have hcard : s.card ≤ (Finset.range (⌊2*r*N⌋₊ + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun j : Fin N => j.val - i.val)
      · intro j hj
        have h := (abs_le.mp (Finset.mem_filter.mp hj).2).2
        have hji : i.val ≤ j.val := Finset.min'_le s j hj
        apply Finset.mem_range.mpr
        apply Nat.lt_succ_of_le
        apply Nat.le_floor
        rw [Nat.cast_sub hji]
        apply (div_le_iff₀ hn').mp
        rw [sub_div]
        linarith
      · intro j hj k hk h
        have hj' : i.val ≤ j.val := Finset.min'_le s j hj
        have hk' : i.val ≤ k.val := Finset.min'_le s k hk
        apply Fin.ext
        dsimp only at h
        omega
    rw [Finset.card_range] at hcard
    have h' : (s.card : ℝ) ≤ (⌊2*r*N⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
    exact h'.trans (add_le_add (Nat.floor_le (by positivity)) le_rfl)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Work with one lift of a deleted point. The shift may be the marked
term x b or zero for a pure pair. The dual period coordinates are real. -/
theorem bad_period_disc {I X : Type*} [Fintype I] [Fintype X] {N : ℕ} (hn : 0 < N)
    (e : I ≃ X × (Fin N × Fin N)) (shift : X → ℂ) (ω₁ ω₂ p : ℂ)
    (u v : ℂ →L[ℝ] ℝ) (hu : u ω₁ = 1) (hu' : u ω₂ = 0)
    (hv : v ω₁ = 0) (hv' : v ω₂ = 1)
    {C ε : ℝ} (hc : 0 ≤ C) (hε : 0 ≤ ε) (cu : ‖u‖ ≤ C) (cv : ‖v‖ ≤ C) :
    ∃ s : Finset I, (s.card : ℝ) ≤ (16*C*ε + (N : ℝ)⁻¹)^2 * Fintype.card I ∧
      ∀ i, dist (shift (e i).1 + (((e i).2.1.val : ℝ)/N) • ω₁ +
        (((e i).2.2.val : ℝ)/N) • ω₂) p ≤ 8*ε → i ∈ s := by
  choose t ht hmem using fun x : ℝ => short_period_list hn x (8*C*ε) (by positivity)
  have hsize (x : ℝ) : ((t x).card : ℝ) ≤ (16*C*ε + (N : ℝ)⁻¹)*N := by
    rw [show 16*C*ε = 2*(8*C*ε) by ring]
    exact ht x
  apply bad_elliptic_grid e (fun x => t (u (p - shift x))) (fun x => t (v (p - shift x)))
    (fun _ => hsize _) (fun _ => hsize _)
  intro i hi
  rw [dist_eq_norm] at hi
  have proj (f : ℂ →L[ℝ] ℝ) (hf : ‖f‖ ≤ C) :
      |f (shift (e i).1 + (((e i).2.1.val : ℝ)/N) • ω₁ +
        (((e i).2.2.val : ℝ)/N) • ω₂ - p)| ≤ 8*C*ε := by
    rw [← Real.norm_eq_abs]
    refine (f.le_opNorm _).trans ?_
    exact (mul_le_mul hf hi (norm_nonneg _) hc).trans_eq (by ring)
  constructor
  · apply hmem
    have h := proj u cu
    rw [map_sub, map_add, map_add, map_smul, map_smul, hu, hu', smul_eq_mul,
      smul_eq_mul, mul_one, mul_zero, add_zero] at h
    rw [map_sub]
    convert h using 2 <;> ring
  · apply hmem
    have h := proj v cv
    rw [map_sub, map_add, map_add, map_smul, map_smul, hv, hv', smul_eq_mul,
      smul_eq_mul, mul_zero, mul_one, add_zero] at h
    rw [map_sub]
    convert h using 2 <;> ring

end Q484.Height
