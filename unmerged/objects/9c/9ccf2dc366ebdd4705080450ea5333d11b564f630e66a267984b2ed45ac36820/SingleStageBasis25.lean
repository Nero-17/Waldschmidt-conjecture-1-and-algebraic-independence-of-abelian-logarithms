import Q484.General.Section
import Q484.HeightFull.Rank61SingleStage
namespace Q484.HeightGrid
open Q484.Height Q484.Readout Q484.Stopping Q484.Scales Q484.Crystal Filter
open scoped Classical
theorem singleStageBasis25 {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {k b : ℕ} (hb : 0 < b)
    (Φ : ((Fin k → Col I J) → ℚ) →ₗ[ℚ] ℚ) :
    ∀ᶠ l : ℕ in atTop, ∀ (j : ℕ) (w : SingleCol I J → ℂ)
      (H : ℕ → ℤ) (ε : ℕ → ℝ),
    (∀ i < j, H i ≤ ((2^prevBits b l j : ℕ) : ℤ)) →
    let forms := stageForms (symmetryForms (SingleCol I J) k) (pureCoordinates k w) H ε j
    let U := equationSpace ℚ forms ⊓ LinearMap.ker (Φ.comp (diagonalTensor ℚ k))
    ∃ r : ℕ, ∃ v : Module.Basis (Fin r) ℤ (rationalLattice U),
      (∀ i a, |(v i).val a| ≤ (2:ℤ)^Scales.count b l j) ∧
      U = Submodule.span ℚ (Set.range fun i => fun a => ((v i).val a : ℚ)) := by
  filter_upwards [Q484.General.section_basis hb rfl (Φ.comp (diagonalTensor ℚ k))] with l hs
  intro j w H ε prev forms U
  exact hs j forms (pure_stage_hb k w H ε j _ (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2:ℕ)) _)) prev)
#print axioms singleStageBasis25
end Q484.HeightGrid

