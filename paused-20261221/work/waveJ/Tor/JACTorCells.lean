import JABTorCells
import Mathlib

open MeasureTheory
open scoped NNReal
namespace Q484.Local

theorem fw_half_open_coords {X I : Type} [MeasurableSpace X]
    (u : X → I → ℝ) (hu : Measurable u) :
    Measurable (fun x i => Int.fract (u x i)) ∧
    ∀ x i, Int.fract (u x i) ∈ Set.Ico (0 : ℝ) 1 := by
  constructor
  · apply measurable_pi_lambda
    intro i
    have h : Measurable (fun x => u x i) := (measurable_pi_apply i).comp hu
    simp only [Int.fract]
    exact h.sub ((show Measurable (fun z : ℤ => (z : ℝ)) from measurable_of_countable _).comp h.floor)
  · exact fun x i => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem fw_half_open_section {X I : Type} [AddCommGroup X] [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [MeasurableAdd X]
    (u : X → I → ℝ) (hu : Measurable u) (q : (I → ℝ) →+ X) (hq : Measurable q)
    (hr : ∀ x, q (u x) = x) (hp : ∀ v : I → ℤ, q (fun i => (v i : ℝ)) = 0)
    (N : ℕ) (hn : 0 < N) :
    (∀ x, N • q (fun i => Int.fract (u x i) / (N : ℝ)) = x) ∧
    MeasurableSet (Set.range (fun x => q (fun i => Int.fract (u x i) / (N : ℝ)))) := by
  have hs : ∀ x, N • q (fun i => Int.fract (u x i) / (N : ℝ)) = x := by
    intro x
    rw [← map_nsmul]
    have he : N • (fun i => Int.fract (u x i) / (N : ℝ)) =
        u x - (fun i => (⌊u x i⌋ : ℝ)) := by
      funext i
      change N • (Int.fract (u x i) / (N : ℝ)) = Int.fract (u x i)
      have hn' : (N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ hn']
    rw [he, map_sub, hr, hp (fun i => ⌊u x i⌋), sub_zero]
  refine ⟨hs, ?_⟩
  have hm : Measurable (fun x => q (fun i => Int.fract (u x i) / (N : ℝ))) := by
    refine hq.comp (show Measurable (fun (x : X) (i : I) => Int.fract (u x i) / (N : ℝ)) from ?_)
    apply measurable_pi_lambda
    intro i
    exact ((measurable_pi_apply i).comp (fw_half_open_coords u hu).1).div_const _
  have hmN : Measurable (fun x : X => N • x) := by
    have heq : (fun x : X => N • x) = (fun x => q (N • u x)) := by
      funext x
      rw [map_nsmul, hr]
    rw [heq]
    refine hq.comp (show Measurable (fun x => N • u x) from ?_)
    apply Measurable.of_eval
    intro i
    change Measurable (fun x => N • u x i)
    simp only [nsmul_eq_mul]
    exact measurable_const.mul ((measurable_pi_apply i).comp hu)
  have he : Set.range (fun x => q (fun i => Int.fract (u x i) / (N : ℝ))) =
      {x : X | q (fun i => Int.fract (u (N • x) i) / (N : ℝ)) = x} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      simp only [Set.mem_setOf_eq, hs]
    · exact fun hx => ⟨N • x, hx⟩
  rw [he]
  exact measurableSet_eq_fun (hm.comp hmN) measurable_id

theorem fw_half_open_grid_count {X I E : Type} [AddCommGroup X] [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [MeasurableAdd X] [SeminormedAddCommGroup E]
    (mass : Measure X) [Measure.IsAddLeftInvariant mass] [IsProbabilityMeasure mass]
    (u : X → I → ℝ) (hu : Measurable u) (q : (I → ℝ) →+ X) (hq : Measurable q)
    (hr : ∀ x, q (u x) = x) (hp : ∀ v : I → ℤ, q (fun i => (v i : ℝ)) = 0)
    (s : X → E) (hs : LocallyLipschitz s) {D C ε : ℝ} (hc : 0 ≤ C) (hD : 0 ≤ D)
    (hvol : ∀ t : ℝ, 0 < t → (mass {y | ‖s y‖ ≤ t}).toReal ≤ C * t ^ ε) :
    ∃ K : ℝ≥0, ∀ (N : ℕ), 0 < N → ∀ G T : Finset X,
      (∀ x, x ∈ G ↔ N • x = 0) → T ⊆ G → ∀ a : X,
      (∀ i ∈ T, ‖s (a + i)‖ ≤ 1 / (N : ℝ)) →
      (∀ v : I → ℝ, (∀ i, v i ∈ Set.Ico (0 : ℝ) 1) →
        ∀ y, dist (q (fun i => v i / (N : ℝ)) + y) y ≤ D / N) →
      (T.card : ℝ) ≤ C * (1 + (K : ℝ) * D) ^ ε * (N : ℝ) ^ (-ε) * G.card := by
  obtain ⟨K, hk⟩ := fw_local_kernel_grid_count mass s hs hc hD hvol
  refine ⟨K, ?_⟩
  intro N hn G T hg ht a hcenter hd
  obtain ⟨hl, hb⟩ := fw_half_open_section u hu q hq hr hp N hn
  exact hk N hn G T hg ht a _ hl hb hcenter
    (fun z => hd _ ((fw_half_open_coords u hu).2 z))

end Q484.Local
