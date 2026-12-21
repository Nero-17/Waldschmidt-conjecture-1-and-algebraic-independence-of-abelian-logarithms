import JZTowerPrime
import JZTowerRank

namespace Q484.Local
open NumberField MvPolynomial IsDedekindDomain
open scoped Classical NumberField

theorem towerPrimeNormOfCompat {F K : Type} [Field F] [NumberField F]
    [NormedField K] [Algebra F K] (prime : HeightOneSpectrum (𝓞 F))
    (compat : ∀ x : F, ‖algebraMap F K x‖ ≤ 1 → prime.valuation F x ≤ 1)
    {p : ℕ} (hp : prime.valuation F (p : F) < 1) : ‖(p : K)‖ < 1 := by
  by_contra! h
  have hne : (p : F) ≠ 0 := by
    intro hz
    have hk := congrArg (algebraMap F K) hz
    rw [map_natCast, map_zero] at hk
    rw [hk, norm_zero] at h
    exact (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) h
  have hi := compat (p : F)⁻¹ (by
    rw [map_inv₀, map_natCast, norm_inv]
    exact inv_le_one_of_one_le₀ h)
  have hle : prime.valuation F (p : F) * prime.valuation F ((p : F)⁻¹) ≤
      prime.valuation F (p : F) * 1 := by
    gcongr
  rw [← map_mul, mul_inv_cancel₀ hne, map_one, mul_one] at hle
  exact hp.not_ge hle

theorem towerPrimeRegularRows {F G K I B D S V : Type}
    [Field F] [NumberField F] [AddCommGroup G] [NormedField K]
    [IsUltrametricDist K] [Algebra F K] [Fintype I]
    (prime : HeightOneSpectrum (𝓞 F))
    (compat : ∀ x : F, ‖algebraMap F K x‖ ≤ 1 → prime.valuation F x ≤ 1)
    {p N : ℕ} (hp : prime.valuation F (p : F) < 1) (hc : p.Coprime N)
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
  have hpK := towerPrimeNormOfCompat prime compat hp
  have hempty := Q484.HeightGrid.towerPrimeReceiveBadRowsEmpty hpK hc H coord
    zero ball expansion proj hne ht shift hu deleted hd
  intro u d i k r
  exact reg u d i (by rw [hempty]; simp) k r

end Q484.Local
