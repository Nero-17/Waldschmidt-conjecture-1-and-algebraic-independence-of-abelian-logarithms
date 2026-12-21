import JBTowerValuation

namespace Q484.Local
open NumberField MvPolynomial IsDedekindDomain
open scoped Classical NumberField

theorem towerPrimeRegularRowsOfLiesOver {F G K I B D S V : Type}
    [Field F] [NumberField F] [AddCommGroup G] [NormedField K]
    [IsUltrametricDist K] [Algebra F K] [Fintype I]
    (prime : HeightOneSpectrum (𝓞 F))
    (compat : ∀ x : F, ‖algebraMap F K x‖ ≤ 1 → prime.valuation F x ≤ 1)
    {p N : ℕ} [prime.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] (hc : p.Coprime N)
    (l : FinitePlace F)
    (H : AddSubgroup G) (coord : G → K)
    (zero : ∀ z ∈ H, coord z = 0 → z = 0)
    (ball : ∀ z ∈ H, ‖coord z‖ < 1)
    (expansion : ∀ z ∈ H, N • z = 0 → ‖(N : K) * coord z‖ ≤ ‖coord z‖ ^ 2)
    (proj : I → G) (hne : ∀ i, proj i ≠ 0) (ht : ∀ i, N • proj i = 0)
    (shift : B → I → G) (hu : ∀ j i, shift j i ∈ H)
    (deleted : B → Finset G) (hd : ∀ j, ∀ b ∈ deleted j, b ∈ H)
    (raw : S → Matrix (I × D) (I × D) (MvPolynomial V F))
    (b : FinitePlace F → ℝ)
    (reg : ∀ (u : S) (d : V →₀ ℕ) (i : I),
      i ∉ (Finset.univ.filter fun t => ∃ j, ∃ x ∈ deleted j, proj t + shift j t - x ∈ H) →
      ∀ k r, l ((raw u (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ b l) :
    ∀ (u : S) (d : V →₀ ℕ) (i : I) (k r : D),
      l ((raw u (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ b l := by
  exact towerPrimeRegularRows prime compat (towerValuationOfLiesOver prime p) hc l H coord
    zero ball expansion proj hne ht shift hu deleted hd raw b reg

end Q484.Local
