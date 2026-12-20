import Q484.SignedFull.SinglePullRationalBasis29
import Q484.SignedFull.SingleFourCount26
namespace Q484.HeightGrid
open Q484.Height Q484.Readout Q484.Crystal Q484.Stopping Q484.Main Q484.Scales Filter
open scoped Classical
theorem singlePullOriginalCount30 {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    {k b : ℕ} (hb : 0 < b) (φ : ((Fin k → Col I J) → ℚ) →ₗ[ℚ] ℚ) :
    ∀ᶠ l : ℕ in atTop, ∀ (j : ℕ) (z : SingleCol I J → ℂ) (ε : ℕ → ℝ),
    0 < ε j →
    let h := pureCoordinates k z
    let F := fun t => stageForms (symmetryForms (Col I J) k)
      (diagonalTensor ℂ k h) (cutoff b l) ε t
    let V := equationSpace ℚ (F j) ⊓ LinearMap.ker φ
    let W := equationSpace ℚ (singlePullForms28 k (F j)) ⊓ LinearMap.ker (φ.comp (diagonalTensor ℚ k))
    equationSpace ℚ (F (j+1)) = equationSpace ℚ (F j) →
    W = V.comap (diagonalTensor ℚ k) ∧ Module.finrank ℚ W = Module.finrank ℚ V ∧
    ∃ n : ℕ, ∃ v : Module.Basis (Fin n) ℤ (rationalLattice W),
      (∀ i a, |(v i).val a| ≤ (2:ℤ)^Scales.count b l j) ∧
      W = Submodule.span ℚ (Set.range fun i => fun a => ((v i).val a : ℚ)) := by
  filter_upwards [Q484.General.section_basis hb rfl φ,eventually_ge_atTop 1] with l hs hl
  intro j z ε hp h F V W stop
  have hc : 1 ≤ cutoff b l j := one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2)
  have inv : ∀ x ∈ equationSpace ℚ (F j), diagonalTensor ℚ k (selectTensor ℚ k x) = x := by
    intro x hx
    rw [← stop] at hx
    exact singleStageDiagonal24 (h:=h) (H:=cutoff b l) (ε:=ε) (Nat.lt_succ_self j) hc hp hx
  refine singlePullRationalBasis29 (F j) φ inv (hs j (F j) ?_)
  exact pure_stage_hb k (z ∘ collapseCol) (cutoff b l) ε j _
    (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2:ℕ)) _))
    (fun _ hi => previous_cutoff hb hl hi)
#print axioms singlePullOriginalCount30
end Q484.HeightGrid
