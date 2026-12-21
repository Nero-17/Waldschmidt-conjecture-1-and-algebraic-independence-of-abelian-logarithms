import Mathlib
open MeasureTheory
namespace Q484.PackSeven

theorem smoothed_indicator {X Ω : Type*} [PseudoMetricSpace X] [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (x : X) (path : Ω → ℕ → X)
    (δ : X → ℝ) (η : ℝ) (q : ℕ) (hη : 0 < η) (hq : 0 < q)
    (hlip : ∀ y z, |δ y - δ z| ≤ dist y z)
    (h0 : ∀ ω, path ω 0 = x)
    (hstep : ∀ ω, ∀ k < q, dist (path ω (k+1)) (path ω k) ≤ η / (2 * (q : ℝ))) :
    (3 * η ≤ δ x →
      (∫ ω, if 2*η < δ (path ω q) then (1 : ℝ) else 0 ∂ν) = 1) ∧
    (δ x ≤ η →
      (∫ ω, if 2*η < δ (path ω q) then (1 : ℝ) else 0 ∂ν) = 0) := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hhalf (ω : Ω) : |δ (path ω q) - δ x| ≤ η/2 := by
    have hbound : ∀ k ≤ q, |δ (path ω k) - δ x| ≤ (k : ℝ) * (η / (2 * (q : ℝ))) := by
      intro k
      induction k with
      | zero => intro _; simp [h0]
      | succ k ih =>
        intro hk
        have hs := (hlip (path ω (k+1)) (path ω k)).trans (hstep ω k hk)
        calc
          _ = |(δ (path ω (k+1)) - δ (path ω k)) + (δ (path ω k) - δ x)| := by
            rw [sub_add_sub_cancel]
          _ ≤ η / (2 * (q : ℝ)) + (k : ℝ) * (η / (2 * (q : ℝ))) := (abs_add_le _ _).trans (add_le_add hs (ih (Nat.le_of_succ_le hk)))
          _ = ((k+1 : ℕ) : ℝ) * (η / (2 * (q : ℝ))) := by push_cast; ring
    exact (hbound q le_rfl).trans (le_of_eq (by field_simp))
  constructor
  · intro hfar
    have h : ∀ ω, 2*η < δ (path ω q) := by
      intro ω
      linarith [(abs_le.mp (hhalf ω)).1]
    simp [h]
  · intro hnear
    have h : ∀ ω, ¬ 2*η < δ (path ω q) := by
      intro ω
      linarith [(abs_le.mp (hhalf ω)).2]
    simp [h]

end Q484.PackSeven

