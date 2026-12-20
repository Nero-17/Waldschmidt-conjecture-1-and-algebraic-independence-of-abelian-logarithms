import Q484.HeightFull.ChartRay

namespace Q484.HeightGrid
open Q484.Height Q484.Mixed Q484.Signed Filter Topology
noncomputable section
variable {I K : Type} [LinearOrder I] [NontriviallyNormedField K] [CharZero K]
    [CompleteSpace K] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]

theorem marked_central_coordinate (g : Kˣ →* Multiplicative K)
    (hg : NormalizedLog p (RingHom.id K) g) :
    ∃ V ∈ 𝓝 (1 : K), ∀ (S U : K → K) (q chi s d : I → K) (D : PairIndex I → K)
    (e : PairIndex I) (n₀ : ℕ) (L : K) (y : ℕ → K),
    let H := fun a => s e.val.2 * S (a+q e.val.2) / (S a * S (q e.val.2))
    (∀ i, s i ≠ 0) → q e.val.1 ≠ 0 → S (q e.val.2) ≠ 0 →
    HasDerivAt S (chi e.val.2 * S (q e.val.2)) (q e.val.2) →
    HasDerivAt U 0 0 → U 0 = 1 → (∀ x, S x = x * U x) →
    y 1 = s e.val.2 * D e / (d e.val.1 * d e.val.2) →
    (∀ m : ℕ, 0 < m → H (m*q e.val.1) ≠ 0) →
    (∀ m : ℕ, 0 < m → y (m+1) = y m * y 1 * poincareCocycle H (m*q e.val.1) (q e.val.1)) →
    y 1 / H (q e.val.1) ∈ V →
    Tendsto (fun n : ℕ => ((p : K)^n*q e.val.1*y (p^n) / s e.val.2 - 1) / (p : K)^n)
      atTop (𝓝 L) →
    (n₀ : K) * L = chartArgument (fun j : PairIndex I => j.val.1) (fun j => j.val.2) n₀
      (cmReceivingFrame g S q chi s d D 0) (some (.inr e)) := by
  refine ⟨_,fibre_power_limit p g hg,?_⟩
  intro S U q chi s d D e n₀ L y H hs hz hq hS hU hu hσ hy nz step near limit
  have lim := near S U (q e.val.2) (q e.val.1) (chi e.val.2) (s e.val.2)
    hS hq hU hu (hs _) hz hσ y nz step rfl
  have hL := tendsto_nhds_unique limit lim
  rw [hy] at hL
  rw [hL,← fibreArgument_frame g S q chi s d D n₀ hs]
  rfl

end
end Q484.HeightGrid
