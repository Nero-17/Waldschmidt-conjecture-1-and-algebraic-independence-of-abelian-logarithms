import JAHNSevenRadius
import JAINSevenSection

namespace Q484.AddGauss
variable {G K σ ι J : Type*} [AddCommGroup G] [NormedField K]
    [IsUltrametricDist K] [Finite ι] [Fintype J]

theorem jaiNSeven_section_polynomial_bound
    (u : G → J → K) (P : ι → MvPolynomial σ K)
    (hpoly : ∀ x y j, ∃ i, ∃ z : σ → K, (∀ k, ‖z k‖ ≤ 1) ∧
      (u (x + y) - (u x + u y)) j = MvPolynomial.eval z (P i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, ‖u (x + y) - (u x + u y)‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := jahNSeven_unit_family P
  have hn : 0 ≤ B := zero_le_one.trans hB
  refine ⟨B, hn, ?_⟩
  intro x y
  apply (pi_norm_le_iff_of_nonneg hn).2
  intro j
  obtain ⟨i,z,hz,he⟩ := hpoly x y j
  rw [he]
  exact hb i z hz

theorem jaiNSeven_section_polynomial_torsion
    (u : G → J → K) (hzero : u 0 = 0) (P : ι → MvPolynomial σ K)
    (hpoly : ∀ x y j, ∃ i, ∃ z : σ → K, (∀ k, ‖z k‖ ≤ 1) ∧
      (u (x + y) - (u x + u y)) j = MvPolynomial.eval z (P i)) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x y, ‖u (x + y) - (u x + u y)‖ ≤ B) ∧
      ∀ T : G, ∀ N : ℕ, N • T = 0 → ‖N • u T‖ ≤ B := by
  obtain ⟨B,hB,herr⟩ := jaiNSeven_section_polynomial_bound u P hpoly
  exact ⟨B,hB,herr,fun T N hT => n7_section_multiple_bound u hzero B hB herr T N hT⟩

end Q484.AddGauss
