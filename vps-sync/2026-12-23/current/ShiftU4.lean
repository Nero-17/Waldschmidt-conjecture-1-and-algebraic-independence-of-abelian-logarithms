import ShiftU4Basis
import ShiftU4Scales
import Q484.Scales.Assembly
open Module MeasureTheory Filter Q484.Unnumbered Q484.Scales Q484.Main Q484.Stopping
namespace Q484.ShiftU4

theorem intrinsic_at_stages {b d : ℕ} {j : ℕ → ℕ} (hb : 0 < b)
    (hj : ∀ᶠ r in atTop, j r < d) {η : ℝ} (hη : 0 < η) (k : ℕ) :
    0 < η / 2 ∧ ∀ᶠ r in atTop,
      ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin b)))
        (L : Submodule ℤ W) [DiscreteTopology L] [IsZLattice ℝ L] (index : ℕ),
      let D := (degree b r (j r) : ℝ)
      let shift := 2 * (1 / (100 * (b : ℝ) * k)) * k * finrank ℝ W
      ((∃ v : Basis (Fin (finrank ℝ W)) ℤ L,
        D ^ (η + shift) * (∏ i, ‖fun t : Fin b => (v i).val.val t‖) ≤ index) →
        D ^ (η / 2 + shift) * ZLattice.covolume L volume ≤ index) ∧
      (D ^ (η + shift) * ZLattice.covolume L volume ≤ index →
        ∃ v : Basis (Fin (finrank ℝ W)) ℤ L,
        D ^ (η / 2 + shift) * (∏ i, ‖fun t : Fin b => (v i).val.val t‖) ≤ index) := by
  obtain ⟨hp,hu⟩ := intrinsic_budget hη b
  have ht : Tendsto (fun r => (degree b r (j r) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (degree_top_stages hb hj)
  refine ⟨hp, ?_⟩
  filter_upwards [ht.eventually hu] with r hr
  intro W L _ _ index D shift
  let a : W →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin b) :=
    { toLinearMap := W.subtype, norm_map' := fun _ => rfl }
  exact hr L a shift (index : ℝ)

end Q484.ShiftU4
