import Q484.Curve.IncidenceDim

namespace Q484.Curve

universe u

/-- Free rows on a curve cannot parametrize a generic chart in the
simple case with rank gap at least two and nonzero value in every block. -/
theorem hits_simple_chart_impossible {ι F : Type*} {K L : Type u}
    [Fintype ι] [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (n b m g rank : ℕ) (s : ι → ℕ)
    (hg : g = Fintype.card ι * n * (b * n))
    (hr : rank = Fintype.card ι * n * (m * n))
    (hgap : rank + 2 ≤ g) (hs : ∀ i, 1 ≤ s i)
    (hsub : ∀ i, s i ≤ m * n)
    (x : (Σ _j : ι, Fin (m * n) × Fin (b * n - m * n)) → L)
    (hx : AlgebraicIndependent F x) (hk : Algebra.trdeg F K ≤ 1)
    (free : ∀ j, Fin (m * n - s j) → Fin (m * n))
    (hrows : ∀ j (p : Fin (m * n)) (q : Fin (b * n - m * n)),
      ∃ (c : K) (w : Fin (m * n - s j) → K),
        x ⟨j, p, q⟩ = algebraMap K L c +
          ∑ t, algebraMap K L (w t) * x ⟨j, free j t, q⟩) : False := by
  obtain ⟨hsub', d, hd, hf⟩ := curve_chart_incidence
    (fun _ : ι => m * n) (fun _ : ι => b * n) s hsub x hx hk free hrows
  exact (by decide : ¬ (2 : ℕ) ≤ 1)
    ((hits_simple_threshold n b m g rank s hg hr hgap hs).trans
      (hits_incidence_bound (fun _ : ι => m * n) (fun _ : ι => b * n)
        s d hsub' hd hf))

end Q484.Curve
