import Q484.Katz.ModelZero

namespace Q484.Katz

section
variable {K : Type} [Field K] [CharZero K] [DecidableEq K]

/-- The short models used by the ordinary Katz zero predicate. -/
def entry76Curve (j : K) : WeierstrassCurve K :=
  if j = 0 then shortModel 0 1 else if j = 1728 then shortModel 1 0 else shortCurve j

theorem entry76Curve_zero : entry76Curve (0 : K) = shortModel 0 1 := by
  rw [entry76Curve,if_pos rfl]

theorem entry76Curve_1728 : entry76Curve (1728 : K) = shortModel 1 0 := by
  rw [entry76Curve,if_neg (by norm_num : (1728 : K) ≠ 0),if_pos rfl]

theorem entry76Curve_other {j : K} (h₀ : j ≠ 0) (h₁ : j ≠ 1728) :
    entry76Curve j = shortCurve j := by
  rw [entry76Curve,if_neg h₀,if_neg h₁]

private theorem entry76Curve_spec (j : K) :
    ∃ h : (entry76Curve j).IsElliptic, letI := h; (entry76Curve j).j = j := by
  by_cases h₀ : j = 0
  · subst j
    rw [entry76Curve_zero]
    exact ⟨shortModel_zero_elliptic,shortModel_j_zero⟩
  by_cases h₁ : j = 1728
  · subst j
    rw [entry76Curve_1728]
    exact ⟨shortModel_1728_elliptic,shortModel_j_1728⟩
  rw [entry76Curve_other h₀ h₁]
  exact ⟨shortCurve_elliptic h₀ h₁,shortCurve_j h₀ h₁⟩

theorem entry76Curve_elliptic (j : K) : (entry76Curve j).IsElliptic :=
  (entry76Curve_spec j).choose

theorem entry76Curve_j (j : K) :
    letI := entry76Curve_elliptic j
    (entry76Curve j).j = j :=
  (entry76Curve_spec j).choose_spec

end

namespace ModelData
variable {F K : Type} [Field F] [NormedField K] [CharZero K] [DecidableEq K]
    (G : ModelData F K)

theorem zeros_zero :
    G.family.zeroAt 0 ↔ G.ordinary (shortModel 0 1) ∧ G.value (shortModel 0 1) = 0 := by
  simp only [ShortFamily.zeroAt,if_pos rfl,ShortFamily.zeroModel,G.family_value]
  rfl

theorem zeros_1728 :
    G.family.zeroAt 1728 ↔ G.ordinary (shortModel 1 0) ∧ G.value (shortModel 1 0) = 0 := by
  simp only [ShortFamily.zeroAt,if_neg (by norm_num : (1728 : K) ≠ 0),if_pos rfl,
    ShortFamily.zeroModel,G.family_value]
  rfl

theorem entry76_zeros (j : K) :
    G.family.zeroAt j ↔ G.ordinary (entry76Curve j) ∧ G.value (entry76Curve j) = 0 := by
  by_cases h₀ : j = 0
  · subst j
    rw [entry76Curve_zero]
    exact G.zeros_zero
  by_cases h₁ : j = 1728
  · subst j
    rw [entry76Curve_1728]
    exact G.zeros_1728
  rw [entry76Curve_other h₀ h₁]
  simp only [ShortFamily.zeroAt,if_neg h₀,if_neg h₁,ShortFamily.zeroModel,G.family_value]
  rfl

theorem entry76_model (j : K) :
    ∃ W : WeierstrassCurve K, ∃ h : W.IsElliptic, letI := h
      W.j = j ∧ (G.family.zeroAt j ↔ G.ordinary W ∧ G.value W = 0) :=
  ⟨entry76Curve j,entry76Curve_elliptic j,entry76Curve_j j,G.entry76_zeros j⟩

#print axioms zeros_zero
#print axioms zeros_1728
#print axioms entry76_model
end ModelData
end Q484.Katz
