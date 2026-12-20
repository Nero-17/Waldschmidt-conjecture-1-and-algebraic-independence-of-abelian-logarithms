import Q484.Readout.FullGridPerm
import Q484.Unnumbered.Intrinsic

open Module Filter
namespace Q484.Readout
variable {N : ℕ} [NeZero N] {I G E : Type}
  [Fintype I] [DecidableEq I] [Group G] [AddCommGroup E] [DistribMulAction G E]

theorem ordered_rows_of_rational_multiple
    (label : (I → ZMod N) →+ E) (hinj : Function.Injective label)
    (honto : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q R : E) (hdiv : N • Q = R) (hR : ∀ g : G, g • R = R)
    (k : ℕ) :
    ∃ action : G →* Equiv.Perm (Fin k → FullGrid I N),
      ∀ g p j, (action g p j).1 = (p j).1 ∧
        globalLetter label hinj honto Q (fun s : G => by rw [hdiv, hR]) g
          (globalRow (p j).1.val (p j).2.1 (p j).2.2) =
          globalRow (action g p j).1.val (action g p j).2.1 (action g p j).2.2 := by
  have hQ : ∀ g : G, g • (N • Q) = N • Q := by intro g; rw [hdiv, hR]
  refine ⟨orderedGridPerm label hinj honto Q hQ k, ?_⟩
  intro g p j
  exact ⟨rfl, globalLetter_fullGridPerm label hinj honto Q hQ g (p j)⟩
end Q484.Readout

namespace Q484.Unnumbered
theorem intrinsic_span_budget {η : ℝ} (hη : 0 < η) (b : ℕ) (a : ℝ) (k : ℕ) :
    0 < η / 2 ∧ ∀ᶠ D : ℝ in atTop,
    ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin b)))
      (L : Submodule ℤ W) [DiscreteTopology L] [IsZLattice ℝ L] (index : ℕ),
      ((∃ v : Basis (Fin (finrank ℝ W)) ℤ L,
        D ^ (η + 2*a*k*finrank ℝ W) * basisCost W.subtypeₗᵢ v ≤ (index : ℝ)) →
        D ^ (η / 2 + 2*a*k*finrank ℝ W) * ZLattice.covolume L ≤ (index : ℝ)) ∧
      (D ^ (η + 2*a*k*finrank ℝ W) * ZLattice.covolume L ≤ (index : ℝ) →
        ∃ v : Basis (Fin (finrank ℝ W)) ℤ L,
          D ^ (η / 2 + 2*a*k*finrank ℝ W) * basisCost W.subtypeₗᵢ v ≤ (index : ℝ)) := by
  obtain ⟨hp, hu⟩ := intrinsic_budget hη b
  refine ⟨hp, ?_⟩
  filter_upwards [hu] with D hD
  intro W L _ _ index
  exact hD L W.subtypeₗᵢ (2*a*k*finrank ℝ W) index
end Q484.Unnumbered
