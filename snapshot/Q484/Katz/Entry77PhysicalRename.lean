import Q484.Katz.Entry77MarkParam
import Q484.MixedFull.ProductJetEnvelope

namespace Q484.Katz
open Q484.Mixed Q484.HeightGrid Q484.Tensor Q484.Local Q484.Smooth MvPolynomial

theorem entry77PhysicalRename {L U G : Type} [Field L] [NumberField L] {d J₀ : ℕ}
    (poly : U → G → (Fin d → ℕ) → MvPolynomial (Fin 2 × Fin 2) L)
    {degree : ℕ} {archT costT : ℝ} (ha : 0 ≤ archT)
    (hd : ∀ u y j, (∑ t, j t) ≤ J₀ → (poly u y j).totalDegree ≤ degree)
    (hc : ∀ (τ : L →+* ℂ) u y j, (∑ t, j t) ≤ J₀ → ∀ m₀, ‖τ ((poly u y j).coeff m₀)‖ ≤ archT)
    (env : jointEnvelope (fun z => ∃ u y j, (∑ t, j t) ≤ J₀ ∧ ∃ m₀,
      (poly u y j).coeff m₀ = z) costT) :
    let p := fun u y j => rename entry77Idx (poly u y j)
    (∀ u y j, (∑ t, j t) ≤ J₀ → (p u y j).totalDegree ≤ degree) ∧
    (∀ (τ : L →+* ℂ) u y j, (∑ t, j t) ≤ J₀ → ∀ m₀, ‖τ ((p u y j).coeff m₀)‖ ≤ archT) ∧
    jointEnvelope (fun z => ∃ u y j, (∑ t, j t) ≤ J₀ ∧ ∃ m₀,
      (p u y j).coeff m₀ = z) costT := by
  intro p
  have coeffs (u y j m) : (p u y j).coeff m = 0 ∨
      ∃ n, (poly u y j).coeff n = (p u y j).coeff m := by
    by_cases h : (p u y j).coeff m = 0
    · exact Or.inl h
    unfold p at h ⊢
    obtain ⟨n,rfl,_⟩ := coeff_rename_ne_zero _ _ _ h
    refine Or.inr ⟨n, ?_⟩
    rw [coeff_rename_mapDomain _ entry77Idx_injective]
  refine ⟨fun u y j hj => (totalDegree_rename_le _ _).trans (hd u y j hj), ?_, ?_⟩
  · intro τ u y j hj m
    rcases coeffs u y j m with hz | ⟨n,hn⟩
    · rw [hz, map_zero, norm_zero]
      exact ha
    · rw [← hn]
      exact hc τ u y j hj n
  · apply jointWithZero env
    rintro _ ⟨u,y,j,hj,m,rfl⟩
    rcases coeffs u y j m with hz | h
    · exact Or.inl hz
    · exact Or.inr ⟨u,y,j,hj,h⟩

#print axioms entry77PhysicalRename
end Q484.Katz
