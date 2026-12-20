import Q484.Katz.ChartTransfer

namespace Q484.Katz.ModelData

variable {F K : Type} [Field F] [NormedField K] [CharZero F] [CharZero K]
  [DecidableEq K] [Algebra F K] [IsUltrametricDist K] [IsAlgClosed K]
  [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K] (G : ModelData F K)

theorem entry76_zero_classification (hf : G.formula)
    (horb : ∀ x y, G.family.admissible x y →
      Q484.Crystal.KatzOrbit F (G.frobenius (shortModel x y)))
    (R : WeierstrassCurve K → Type*) [∀ W, Ring (R W)]
    (act : ∀ W, R W →+* AddMonoid.End W.toAffine.Point)
    (realize : ∀ (W : WeierstrassCurve K) [W.IsElliptic],
      ∀ (f : AddMonoid.End W.toAffine.Point) (D : Set W.toAffine.Point),
      Dᶜ.Finite → regularOn W f D → ∃ a : R W, ∀ x ∈ D, act W a x = f x)
    (sb : ∀ (W : WeierstrassCurve K) [W.IsElliptic], G.ordinary W → G.value W = 0 →
      W.j ≠ 0 → W.j ≠ 1728 → Function.Surjective (Int.cast : ℤ → R W))
    {j : K} (hz : G.family.zeroAt j) :
    j = 0 ∨ j = 1728 ∨ Transcendental ℚ j := by
  by_cases h₀ : j = 0
  · exact Or.inl h₀
  by_cases h₁ : j = 1728
  · exact Or.inr (Or.inl h₁)
  obtain ⟨ho,hv⟩ := (G.zeros h₀ h₁).mp hz
  letI := shortCurve_elliptic h₀ h₁
  have e := shortCurve_j h₀ h₁
  have surj := sb (shortCurve j) ho hv (e.trans_ne h₀) (e.trans_ne h₁)
  refine Or.inr (Or.inr ?_)
  intro hj
  obtain ⟨hx,hy⟩ := short_algebraic hj
  have ha : G.family.admissible (shortG₂ j) (shortG₃ j) :=
    ⟨shortDisc_ne_zero h₀ h₁,hx,hy,ho,
      (G.scalar_iff _ _).mpr (scalars_of_end_ring (shortCurve j) (act _) (realize _) surj)⟩
  obtain ⟨hg,_,_,he⟩ := G.family_slope hf hx hy ho
  exact unit_nonzero (horb _ _ ha) hg he ((G.family_value _ _).trans hv)

#print axioms entry76_zero_classification
end Q484.Katz.ModelData
