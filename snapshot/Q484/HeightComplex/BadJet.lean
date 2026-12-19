import Q484.HeightComplex.BadBoundary
import Q484.HeightComplex.BadScale
import Q484.Smooth.JetLayers

namespace Q484.Height
open Q484.Smooth

set_option maxHeartbeats 1200000 in
theorem bad_grid_jet_rows {d N J c budget : ℕ} [NeZero N]
    {V P D Z : Type*} [Fintype P] [PseudoMetricSpace D] [PseudoMetricSpace Z]
    (center : D) (z : V → P → HpGrid d N → D → Z) (pole : V → P → Z)
    (tube : V → P → Finset (HpGrid d N))
    {R C ε κ L : ℝ} (hR : 1 ≤ R) (hc : 50 ≤ c) (hε : ε = (R^c)⁻¹)
    (mesh : (N : ℝ)⁻¹ ≤ ε) (hC : 0 ≤ C)
    (hk : 0 < κ) (hL : 0 ≤ L) (hlk : L*κ ≤ 4)
    (ht : ∀ v j, ((tube v j).card : ℝ) ≤ (16*C*ε + (N : ℝ)⁻¹)^2 *
      Fintype.card (HpGrid d N))
    (sep : ∀ v j x, x ∉ tube v j → 8*ε ≤ dist (z v j x center) (pole v j))
    (lip : ∀ v j (x : HpGrid d N), (∀ i, 8*ε ≤ ((x.toAdd i).val : ℝ)/N ∧
        ((x.toAdd i).val : ℝ)/N ≤ 1-8*ε) →
      ∀ y ∈ Metric.closedBall center (κ*ε),
      dist (z v j x center) (z v j x y) ≤ L * dist y center)
    (cost : (18*(d : ℝ) + Fintype.card P*(16*C+1)^2) * (R^50)⁻¹ *
      Fintype.card (HpGrid d N) * Fintype.card (JetIndex d J) ≤ budget) :
    0 < κ*ε ∧ ∃ bad : V → Finset (Multiplicative (Fin d → ZMod N)), ∀ v,
      (bad v).card * Fintype.card (JetIndex d J) ≤ budget ∧
      (bad v).card * (jetIndices d J).card ≤ budget ∧
      ∀ x ∉ bad v, (∀ i, 8*ε ≤ ((x.toAdd i).val : ℝ)/N ∧
        ((x.toAdd i).val : ℝ)/N ≤ 1-8*ε) ∧
        ∀ j y, y ∈ Metric.closedBall center (κ*ε) →
          4*ε ≤ dist (z v j x y) (pole v j) := by
  have hr : 0 < R := by linarith
  have he : 0 < ε := by rw [hε]; positivity
  obtain ⟨s, hs, inside⟩ := bad_grid_boundary d N he mesh
  obtain ⟨hpos, bad, hbad⟩ := bad_rows_complex center z pole (fun _ => s) tube
    hk he hL hlk (fun _ => hs) ht sep (fun v j x hx => lip v j x (inside x hx))
  refine ⟨hpos, bad, ?_⟩
  intro v
  have hscale := bad_complex_scale (J := Fintype.card P) (B := 18*(d : ℝ))
    hR hc hε mesh hC (by positivity)
  have hb : (bad v).card * Fintype.card (JetIndex d J) ≤ budget := by
    have h := (hbad v).1.trans (mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg _))
    have h' := (mul_le_mul_of_nonneg_right h
      (Nat.cast_nonneg (Fintype.card (JetIndex d J)))).trans cost
    exact_mod_cast h'
  refine ⟨hb, by rw [jetIndices_card_eq]; exact hb, ?_⟩
  intro x hx
  exact ⟨inside x ((hbad v).2 x hx).1, ((hbad v).2 x hx).2⟩

end Q484.Height
