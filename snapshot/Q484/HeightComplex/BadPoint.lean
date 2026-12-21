import Q484.HeightComplex.BadBudget

namespace Q484.Height
open Q484.Smooth Q484.Scales

set_option maxHeartbeats 1400000 in
/-- Common geometric deletion for hpPointModel and goodMarkedSampleModel.
The index P includes all pole lifts of the marked and pure factors. -/
theorem hp_point_bad_rows {d N J c t : ℕ} [NeZero N]
    {V P D Z : Type*} [Fintype P] [PseudoMetricSpace D] [PseudoMetricSpace Z]
    (center : D) (z : V → P → HpGrid d N → D → Z) (pole : V → P → Z)
    (tube : V → P → Finset (HpGrid d N))
    {R C B ε κ L : ℝ} (hR : 1 ≤ R) (ht : 50 ≤ t) (hε : ε = (R^t)⁻¹)
    (mesh : (N : ℝ)⁻¹ ≤ ε) (hB : 0 ≤ B)
    (size : 18*(d : ℝ) + Fintype.card P*(16*B+1)^2 ≤ R^10)
    (reserve : 1 + 2 * ((c+2 : ℕ) : ℝ) ≤ C*R)
    (hk : 0 < κ) (hL : 0 ≤ L) (hlk : L*κ ≤ 4)
    (count : ∀ v j, ((tube v j).card : ℝ) ≤ (16*B*ε + (N : ℝ)⁻¹)^2 *
      Fintype.card (HpGrid d N))
    (sep : ∀ v j x, x ∉ tube v j → 8*ε ≤ dist (z v j x center) (pole v j))
    (lip : ∀ v j (x : HpGrid d N), (∀ i, 8*ε ≤ ((x.toAdd i).val : ℝ)/N ∧
        ((x.toAdd i).val : ℝ)/N ≤ 1-8*ε) →
      ∀ y ∈ Metric.closedBall center (κ*ε),
      dist (z v j x center) (z v j x y) ≤ L * dist y center) :
    (hpDeleted d N J R : ℝ) + (Fintype.card (JetIndex d J × HpGrid d N) : ℝ) *
      (2 * ((c+2 : ℕ) : ℝ)) / R^31 ≤
      C*(R^30)⁻¹*Fintype.card (JetIndex d J × HpGrid d N) ∧
    0 < κ*ε ∧ ∃ bad : V → Finset (Multiplicative (Fin d → ZMod N)), ∀ v,
      Fintype.card (JetIndex d J) * (bad v).card ≤ hpDeleted d N J R ∧
      (bad v).card * ⌊R⌋₊^40 ≤ Fintype.card (HpGrid d N) ∧
      ∀ x ∉ bad v, (∀ i, 8*ε ≤ ((x.toAdd i).val : ℝ)/N ∧
        ((x.toAdd i).val : ℝ)/N ≤ 1-8*ε) ∧
        ∀ j y, y ∈ Metric.closedBall center (κ*ε) →
          4*ε ≤ dist (z v j x y) (pole v j) := by
  have hr : 0 < R := by linarith
  have he : 0 < ε := by rw [hε]; positivity
  obtain ⟨s,hs,inside⟩ := bad_grid_boundary d N he mesh
  obtain ⟨hpos,bad,hbad⟩ := bad_rows_complex center z pole (fun _ => s) tube
    hk he hL hlk (fun _ => hs) count sep (fun v j x hx => lip v j x (inside x hx))
  refine ⟨hp_deleted_reserve d N J c hR reserve,hpos,bad,?_⟩
  intro v
  have hscale := bad_complex_scale (J := Fintype.card P) (B := 18*(d : ℝ))
    hR ht hε mesh hB (by positivity)
  have hb := (hbad v).1.trans (mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg _))
  obtain ⟨h₁,h₂⟩ := hp_deleted_card (J := J) hR size (bad v) hb
  refine ⟨h₁,h₂,?_⟩
  intro x hx
  exact ⟨inside x ((hbad v).2 x hx).1,((hbad v).2 x hx).2⟩

#print axioms hp_point_bad_rows
end Q484.Height
