import Q484.TraceFull.Joint
open scoped NumberField Classical
namespace Q484.TraceFull
open NumberField Q484.Local Q484.Smooth Q484.AddChange Q484.Criterion

theorem pack1431_uniform_height {F I U V : Type} [Field F] [NumberField F]
    [Fintype I] [Fintype U] [Fintype V]
    (M : I → Matrix U V F) (G : I → Ideal (𝓞 F))
    (hne : ∀ i, G i ≠ ⊥) (clear : ∀ i r s, IdealClears (G i) (M i r s)) :
    ∃ H : ℝ, 0 ≤ H ∧
      (∀ i, normalizedLogNorm (G i) / Real.log 2 ≤ H) ∧
      (∀ i (σ : F →ₐ[ℚ] ℂ) r s, normalizedLogNorm (G i) / Real.log 2 +
        Real.logb 2 (max 1 ‖σ (M i r s)‖) ≤ H) ∧
      (∀ i, jointEnvelope (fun z => ∃ r s, M i r s = z) (H * Real.log 2)) ∧
      ∀ B : ℝ, 0 ≤ B → (∀ i, normalizedLogNorm (G i) / Real.log 2 ≤ B) →
        (∀ i (σ : F →ₐ[ℚ] ℂ) r s, normalizedLogNorm (G i) / Real.log 2 +
          Real.logb 2 (max 1 ‖σ (M i r s)‖) ≤ B) → H ≤ B := by
  let S : Finset ℝ := insert 0
    ((Finset.univ.image fun i : I => normalizedLogNorm (G i) / Real.log 2) ∪
     (Finset.univ.image fun z : I × (F →ₐ[ℚ] ℂ) × U × V =>
        normalizedLogNorm (G z.1) / Real.log 2 +
          Real.logb 2 (max 1 ‖z.2.1 (M z.1 z.2.2.1 z.2.2.2)‖)))
  have hS : S.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let H := S.max' hS
  have hH (i : I) : normalizedLogNorm (G i) / Real.log 2 ≤ H := by
    apply Finset.le_max' S
    refine Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl ?_))
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have height (i : I) (σ : F →ₐ[ℚ] ℂ) (r : U) (s : V) :
      normalizedLogNorm (G i) / Real.log 2 + Real.logb 2 (max 1 ‖σ (M i r s)‖) ≤ H := by
    apply Finset.le_max' S
    refine Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr ?_))
    exact Finset.mem_image.mpr ⟨(i,σ,r,s), Finset.mem_univ _, rfl⟩
  refine ⟨H, Finset.le_max' S 0 (Finset.mem_insert_self _ _), hH, height, ?_, ?_⟩
  · intro i
    exact (joint_sample (M i) (G i) (hne i) (clear i) H (height i) (hH i)
      (fun σ => WithLp.toLp 2 (fun j : U × V => σ (M i j.1 j.2))) (fun _ _ _ => rfl)).1
  · intro B hb hd he
    apply Finset.max'_le
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hb
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact hd i
    · obtain ⟨⟨i,σ,r,s⟩,_,rfl⟩ := Finset.mem_image.mp ha
      exact he i σ r s
end Q484.TraceFull
