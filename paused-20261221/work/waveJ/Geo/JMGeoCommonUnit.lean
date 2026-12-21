import JLGeoBallCommon

open NumberField Q484.Local Module
open scoped Classical
namespace Q484.Refs25

/-- Fan–Wan §5.1, Lemma 5.2, as represented by Ball.FanWan52.
Each omitted place imposes the closed unit ball about zero. -/
theorem simultaneous_finite_ball_supports (h : FanWan52)
    (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] [Nonempty I]
    (s : I → Finset (FinitePlace K)) (center : I → FinitePlace K → K)
    (radius : I → FinitePlace K → ℝ) (c : InfinitePlace K → ℂ)
    (r : InfinitePlace K → ℝ)
    (hr : ∀ i, ∀ v ∈ s i, ∃ b : K, b ≠ 0 ∧ v b = radius i v)
    (hc : ∀ w, w.IsReal → (c w).im = 0) (hp : ∀ w, 0 < r w) :
    let t := Finset.univ.biUnion s
    let center' := fun i v => if v ∈ s i then center i v else 0
    let radius' := fun i v => if v ∈ s i then radius i v else 1
    (∀ v ∈ t, ∀ i j, radius' i v ≤ radius' j v →
      v (center' i v - center' j v) ≤ radius' j v) →
    ballThreshold K ≤
      (∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) +
      ∑ v ∈ t, Real.log (Finset.univ.inf' Finset.univ_nonempty
        (fun i : I => radius' i v)) / finrank ℚ K →
    ∃ x : K, (∀ i, ∀ v ∉ s i, v x ≤ 1) ∧
      (∀ i, ∀ v ∈ s i, v (x - center i v) ≤ radius i v) ∧
      ∀ w : InfinitePlace K, ‖w.embedding x - c w‖ ≤ r w := by
  intro t center' radius' compat ht
  have sub : ∀ i, s i ⊆ t := fun i _ hv =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩
  have hr' : ∀ i, ∀ v ∈ t, ∃ b : K, b ≠ 0 ∧ v b = radius' i v := by
    intro i v _
    by_cases hv : v ∈ s i
    · simpa [radius', hv] using hr i v hv
    · exact ⟨1, one_ne_zero, by simp [radius', hv]⟩
  obtain ⟨x, outside, inside, arch⟩ :=
    simultaneous_finite_ball_families h K I t center' radius' c r hr' compat hc hp ht
  refine ⟨x, ?_, ?_, arch⟩
  · intro i v hv
    by_cases hu : v ∈ t
    · simpa [center', radius', hv] using inside i v hu
    · exact outside v hu
  · intro i v hv
    simpa [center', radius', hv] using inside i v (sub i hv)

end Q484.Refs25
