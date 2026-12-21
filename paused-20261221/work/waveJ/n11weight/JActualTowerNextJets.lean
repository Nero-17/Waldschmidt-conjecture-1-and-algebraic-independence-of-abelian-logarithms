import Q484.Curve.IncidenceDim
namespace Q484.Curve
open Module
universe u

theorem towerNextJets {ι F V : Type*} {K L : Type u}
    [Fintype ι] [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (r a : ι → ℕ) (value deriv : ι → V)
    (i : ι) (hi : r i < a i) (hne : value i ≠ 0)
    (hderiv : 2 ≤ a i → deriv i ∉ Submodule.span K {value i}) :
    let s := fun j => finrank K (Submodule.span K {value j, deriv j})
    ∀ (hs : ∀ j, s j ≤ r j)
      (x : (Σ j, Fin (r j) × Fin (a j - r j)) → L)
      (_ : AlgebraicIndependent F x) (_ : Algebra.trdeg F K ≤ 1)
      (free : ∀ j, Fin (r j - s j) → Fin (r j)),
      (∀ j (p : Fin (r j)) (q : Fin (a j - r j)),
        ∃ (b : K) (w : Fin (r j - s j) → K),
          x ⟨j, p, q⟩ = algebraMap K L b +
            ∑ t, algebraMap K L (w t) * x ⟨j, free j t, q⟩) → False := by
  intro s hs x hx hk free hrows
  obtain ⟨hsub, d, hd, hf⟩ := curve_chart_incidence r a s hs x hx hk free hrows
  have inc : Submodule.span K {value i} ≤ Submodule.span K {value i, deriv i} :=
    Submodule.span_mono (by intro z hz; simp only [Set.mem_singleton_iff] at hz; simp [hz])
  have one : finrank K (Submodule.span K {value i}) = 1 := finrank_span_singleton hne
  apply hits_jet_obstruction r a s d hsub hd hf i hi
  · have h := Submodule.finrank_mono inc
    rw [one] at h
    exact h
  · intro ha
    have strict : Submodule.span K {value i} < Submodule.span K {value i, deriv i} := by
      refine lt_of_le_not_ge inc ?_
      intro le
      exact hderiv ha (le (Submodule.subset_span (by simp)))
    have h := Submodule.finrank_lt_finrank_of_lt strict
    rw [one] at h
    exact h

#print axioms towerNextJets
end Q484.Curve
