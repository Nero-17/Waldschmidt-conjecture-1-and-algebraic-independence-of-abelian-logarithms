import Mathlib

namespace Q484.JTreeDescent

variable {K I : Type*} [Field K] [CharZero K] [IsGalois ℚ K] [Fintype I]

theorem rational_span (V : Submodule K (I → K))
    (stable : ∀ σ : K ≃ₐ[ℚ] K, ∀ x ∈ V, (fun i => σ (x i)) ∈ V) :
    V = Submodule.span K {x : I → K | x ∈ V ∧
      ∀ i, x i ∈ Set.range (algebraMap ℚ K)} := by
  classical
  let W := Submodule.span K {x : I → K | x ∈ V ∧
      ∀ i, x i ∈ Set.range (algebraMap ℚ K)}
  apply le_antisymm
  · suffices aux : ∀ s : Finset I, ∀ x ∈ V, (∀ i, i ∉ s → x i = 0) → x ∈ W by
      intro x hx
      exact aux Finset.univ x hx (by simp)
    intro s
    induction s using Finset.strongInductionOn
    · rename_i s ih
      intro x hx hs
      by_cases hz : ∀ i, x i = 0
      · have e : x = 0 := funext hz
        rw [e]
        exact W.zero_mem
      obtain ⟨i, hi⟩ := not_forall.mp hz
      have his : i ∈ s := Classical.byContradiction fun he => hi (hs i he)
      let y := (x i)⁻¹ • x
      have hy : y ∈ V := V.smul_mem _ hx
      have hyi : y i = 1 := by simp [y, hi]
      have hys : ∀ k, k ∉ s → y k = 0 := by
        intro k hk
        simp [y, hs k hk]
      by_cases fixed : ∀ j, ∀ σ : K ≃ₐ[ℚ] K, σ (y j) = y j
      · have hw : y ∈ W := by
          apply Submodule.subset_span
          exact ⟨hy, fun j =>
            (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (y j)).mpr (fixed j)⟩
        simpa [y, smul_smul, hi] using W.smul_mem (x i) hw
      obtain ⟨j, hj⟩ := not_forall.mp fixed
      obtain ⟨σ, hσ⟩ := not_forall.mp hj
      let d := (fun k => σ (y k)) - y
      have hd : d ∈ V := V.sub_mem (stable σ y hy) hy
      have hdj : d j ≠ 0 := sub_ne_zero.mpr hσ
      have hds : ∀ k, k ∉ s → d k = 0 := by
        intro k hk
        simp [d, hys k hk]
      have hjs : j ∈ s := Classical.byContradiction fun he => hdj (hds j he)
      have hdw : d ∈ W := by
        apply ih (s.erase i) (Finset.erase_ssubset his) d hd
        intro k hk
        by_cases e : k = i
        · subst k
          simp [d, hyi]
        exact hds k (fun h => hk (Finset.mem_erase.mpr ⟨e, h⟩))
      have hw : x - (x j / d j) • d ∈ W := by
        apply ih (s.erase j) (Finset.erase_ssubset hjs) _ (V.sub_mem hx (V.smul_mem _ hd))
        intro k hk
        by_cases e : k = j
        · subst k
          simp [smul_eq_mul, div_mul_cancel₀ _ hdj]
        have he : k ∉ s := fun h => hk (Finset.mem_erase.mpr ⟨e, h⟩)
        simp [hs k he, hds k he]
      simpa only [sub_add_cancel] using W.add_mem hw (W.smul_mem (x j / d j) hdw)
  · exact Submodule.span_le.mpr fun _ hx => hx.1

noncomputable def conjugateSpan (S : Set (I → K)) : Submodule K (I → K) :=
  Submodule.span K {x | ∃ (σ : K ≃ₐ[ℚ] K) (y : I → K), y ∈ S ∧ x = fun i => σ (y i)}

theorem conjugateSpan_rational (S : Set (I → K)) :
    conjugateSpan S = Submodule.span K {x : I → K | x ∈ conjugateSpan S ∧
      ∀ i, x i ∈ Set.range (algebraMap ℚ K)} := by
  apply rational_span
  intro σ x hx
  unfold conjugateSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨τ, y, hy, rfl⟩ := hx
    exact Submodule.subset_span ⟨τ.trans σ, y, hy, rfl⟩
  | zero =>
    rw [show (fun i : I => σ ((0 : I → K) i)) = 0 by
      funext i
      simp]
    exact (conjugateSpan S).zero_mem
  | add x y _ _ hx hy =>
    rw [show (fun i => σ ((x + y) i)) =
        (fun i => σ (x i)) + (fun i => σ (y i)) by
      funext i
      simp only [Pi.add_apply, map_add]]
    exact (conjugateSpan S).add_mem hx hy
  | smul a x _ hx =>
    rw [show (fun i => σ ((a • x) i)) = σ a • (fun i => σ (x i)) by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]]
    exact (conjugateSpan S).smul_mem (σ a) hx

end Q484.JTreeDescent
