import Q484.HeightFull.ChosenFrameAlpha

namespace Q484.HeightGrid
open Q484.Height Q484.Signed Q484.Crystal

theorem chosen_frame_bound {I J U T K : Type} [Field K]
    (aix : U ↪ I × Fin 2) (bix₀ : T ↪ J)
    (row col : J → I) (factor : ℕ) (hf : (factor : K) ≠ 0) (Γ : U ⊕ T → K) :
    ∃ x₀ : MarkParam I J → K,
      Γ = chartArgument row col factor x₀ ∘ frameAlphaIndex aix bix₀ ∧
      ∀ {L : Type} [NormedField L] [IsUltrametricDist L] (φ : K →+* L),
        (∀ i, ‖φ (Γ i)‖ ≤ ‖φ (factor : K)‖) → ∀ j, ‖φ (x₀ j)‖ ≤ 1 := by
  classical
  let idx := frameAlphaIndex aix bix₀
  let y : MarkIndex I J → K := fun z =>
    if h : ∃ i, idx i = some z then Γ h.choose / (factor : K) else 0
  let x₀ : MarkParam I J → K := Sum.elim
    (Sum.elim (fun z => y (.inl z)) (fun j => y (.inr j) +
      y (.inl (col j,0)) * y (.inl (row j,1)))) (fun _ => 0)
  refine ⟨x₀,?_,?_⟩
  · have inj : Function.Injective idx := by
      rintro (i|j) (k|l) h <;> simp [idx,frameAlphaIndex] at h <;> subst_vars <;> rfl
    have hx (z : MarkIndex I J) : chartArgument row col factor x₀ (some z) =
        (factor : K) * y z := by
      cases z <;> simp [chartArgument,x₀]
    funext i
    change Γ i = chartArgument row col factor x₀ (idx i)
    cases hi : idx i with
    | none => cases i <;> cases hi
    | some z =>
      have h : ∃ j, idx j = some z := ⟨i,hi⟩
      rw [hx,show y z = Γ h.choose / (factor : K) from dif_pos h, mul_div_cancel₀ _ hf]
      exact congrArg Γ (inj (hi.trans h.choose_spec.symm))
  · intro L _ _ φ hΓ
    have hy (z : MarkIndex I J) : ‖φ (y z)‖ ≤ 1 := by
      unfold y
      split
      · rw [map_div₀, norm_div]
        exact (div_le_iff₀ (norm_pos_iff.mpr ((map_ne_zero φ).mpr hf))).mpr
          (by rw [one_mul]; exact hΓ _)
      · simp
    rintro ((z|j)|i)
    · exact hy (.inl z)
    · change ‖φ (y (.inr j) + y (.inl (col j,0)) * y (.inl (row j,1)))‖ ≤ 1
      rw [map_add, map_mul]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hy _) ?_)
      rw [norm_mul]
      exact (mul_le_mul (hy _) (hy _) (norm_nonneg _) zero_le_one).trans (one_mul _).le
    · simp [x₀]

#print axioms chosen_frame_bound
end Q484.HeightGrid
