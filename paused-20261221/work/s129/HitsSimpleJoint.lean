import Q484.Curve.Hits

namespace Q484.Curve

/-- In the simple equal-multiplicity case the gap alone rules out
the two incidence bounds, even using only the nonzero zeroth jets. -/
theorem hits_simple_incidence_impossible {ι : Type*} [Fintype ι]
    (n b m g rank dimInc : ℕ) (s : ι → ℕ)
    (hg : g = Fintype.card ι * n * (b * n))
    (hr : rank = Fintype.card ι * n * (m * n))
    (hgap : rank + 2 ≤ g) (hs : ∀ i, 1 ≤ s i)
    (hsub : ∀ i, s i ≤ m * n)
    (hdom : (∑ _i : ι, (m * n) * (b * n - m * n)) ≤ dimInc)
    (hfib : dimInc ≤ (∑ i, (m * n - s i) * (b * n - m * n)) + 1) :
    False := by
  have lower := hits_simple_threshold n b m g rank s hg hr hgap hs
  have upper := hits_incidence_bound (fun _ : ι => m * n)
    (fun _ : ι => b * n) s dimInc hsub hdom hfib
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (le_trans lower upper)

end Q484.Curve
