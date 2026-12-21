import JVTorNorm
open MeasureTheory
namespace Q484.Local

theorem fwFrameSublevel {X : Type} [MeasurableSpace X]
    (mass : Measure X) (U : Set X) (f : X → ℂ) (sNorm : X → ℝ)
    {c : ℝ} (hc : 0 < c) (t : ℝ)
    (h : ∀ x ∈ U, c * ‖f x‖ ≤ sNorm x) :
    mass {x | x ∈ U ∧ sNorm x ≤ t} ≤ mass {x | x ∈ U ∧ ‖f x‖ ≤ t / c} := by
  apply measure_mono
  intro x hx
  refine ⟨hx.1, (le_div_iff₀ hc).2 ?_⟩
  rw [mul_comm]
  exact (h x hx.1).trans hx.2

theorem fwChartCompact {X I : Type} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (U : I → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x ∈ K, ∃ i, x ∈ U i) :
    ∃ charts : Finset I, ∀ x ∈ K, ∃ i ∈ charts, x ∈ U i := by
  obtain ⟨charts, h⟩ := hK.elim_finite_subcover U ho
    (fun x hx => Set.mem_iUnion.mpr (hc x hx))
  refine ⟨charts, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h hx)
  obtain ⟨hit, hxi⟩ := Set.mem_iUnion.mp hi
  exact ⟨i, hit, hxi⟩

theorem fwChartPower {I : Type} (s : Finset I) (hs : s.Nonempty)
    (ε C : I → ℝ) (hε : ∀ i ∈ s, 0 < ε i) (hC : ∀ i ∈ s, 0 ≤ C i)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    0 < s.inf' hs ε ∧ (∑ i ∈ s, C i * t ^ (ε i)) ≤
      (∑ i ∈ s, C i) * t ^ (s.inf' hs ε) := by
  constructor
  · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hs ε
    rw [heq]
    exact hε i hi
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht ht1 (Finset.inf'_le ε hi)) (hC i hi)

theorem fwExtendPower (p : ℝ → ℝ) (C a t₀ : ℝ)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (ht₀ : 0 < t₀)
    (hprob : ∀ t : ℝ, 0 < t → p t ≤ 1)
    (hsmall : ∀ t : ℝ, 0 < t → t ≤ t₀ → p t ≤ C * t ^ a)
    (t : ℝ) (ht : 0 < t) :
    p t ≤ (C + (t₀ ^ a)⁻¹) * t ^ a := by
  have hp : 0 < t₀ ^ a := Real.rpow_pos_of_pos ht₀ a
  rw [add_mul]
  by_cases h : t ≤ t₀
  · exact (hsmall t ht h).trans (le_add_of_nonneg_right (by positivity))
  · have hpow := Real.rpow_le_rpow ht₀.le (lt_of_not_ge h).le ha
    calc
      p t ≤ 1 := hprob t ht
      _ = (t₀ ^ a)⁻¹ * t₀ ^ a := (inv_mul_cancel₀ hp.ne').symm
      _ ≤ (t₀ ^ a)⁻¹ * t ^ a := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hp.le)
      _ ≤ C * t ^ a + (t₀ ^ a)⁻¹ * t ^ a := le_add_of_nonneg_left (by positivity)
end Q484.Local
