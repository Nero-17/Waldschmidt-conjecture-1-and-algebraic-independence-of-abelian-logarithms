import JPackSevenSlice
open MeasureTheory
namespace Q484.PackSeven

theorem update_preimage {d : ℕ} (i : Fin d) (s : Fin d → Set ℝ) :
    (fun p : (Fin d → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹'
        Set.pi Set.univ s =
      Set.pi Set.univ (Function.update s i Set.univ) ×ˢ s i := by
  ext p
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
  constructor
  · intro h
    constructor
    · intro j
      by_cases hj : j = i
      · subst j; simp
      · simpa [Function.update_of_ne hj] using h j
    · simpa using h i
  · rintro ⟨h, ht⟩ j
    by_cases hj : j = i
    · subst j; simpa using ht
    · simpa [Function.update_of_ne hj] using h j

theorem update_continuous {d : ℕ} (i : Fin d) :
    Continuous (fun p : (Fin d → ℝ) × ℝ => Function.update p.1 i p.2) := by
  apply continuous_pi
  intro j
  by_cases hj : j = i
  · subst j
    simpa using (continuous_snd : Continuous (fun p : (Fin d → ℝ) × ℝ => p.2))
  · simpa [Function.update_of_ne hj, Function.comp_def] using
      ((continuous_apply j).comp
        (continuous_fst : Continuous (fun p : (Fin d → ℝ) × ℝ => p.1)))

theorem update_preserving {d : ℕ} (i : Fin d) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : (Fin d → ℝ) × ℝ => Function.update p.1 i p.2)
      ((Measure.pi (fun _ : Fin d => ν)).prod ν) (Measure.pi (fun _ : Fin d => ν)) := by
  refine ⟨(update_continuous i).measurable, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (update_continuous i).measurable
      (MeasurableSet.pi Set.countable_univ (fun j _ => hs j)),
    update_preimage, Measure.prod_prod, Measure.pi_pi]
  have he : (∏ j, ν (Function.update s i Set.univ j)) =
        ∏ j ∈ Finset.univ.erase i, ν (s j) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => ν (Function.update s i Set.univ j)) (Finset.mem_univ i)]
    simp only [Function.update_self, measure_univ, one_mul]
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he, mul_comm]
  exact Finset.mul_prod_erase Finset.univ (fun j => ν (s j)) (Finset.mem_univ i)

theorem finite_phase_continuous {d : ℕ} (u : Fin d → ℤ) (s : Finset (Fin d)) :
    Continuous (fun x : Fin d → ℝ => ∏ j ∈ s, phase (u j) (x j)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact continuous_const
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    have hp : Continuous (phase (u j)) :=
      continuous_iff_continuousAt.mpr (fun t => (phase_deriv (u j) t).continuousAt)
    exact (hp.comp (continuous_apply j)).mul ih

theorem cube_slice {d : ℕ} (i : Fin d) (u : Fin d → ℤ)
    (f g : (Fin d → ℝ) → ℂ) (hf : Continuous f) (hg : Continuous g)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (∫ x, f x * g x * (∏ j, phase (u j) (x j)) ∂(Measure.pi (fun _ : Fin d => ν))) =
      ∫ p : (Fin d → ℝ) × ℝ, f (Function.update p.1 i p.2) *
        g (Function.update p.1 i p.2) *
        (∏ j, phase (u j) (Function.update p.1 i p.2 j))
        ∂((Measure.pi (fun _ : Fin d => ν)).prod ν) := by
  have hcont : Continuous (fun x : Fin d → ℝ => f x * g x * (∏ j, phase (u j) (x j))) := by
    apply (hf.mul hg).mul
    exact finite_phase_continuous u Finset.univ
  have hmap := update_preserving i ν
  conv_lhs => rw [← hmap.map_eq]
  exact integral_map hmap.measurable.aemeasurable hcont.aestronglyMeasurable

end Q484.PackSeven

