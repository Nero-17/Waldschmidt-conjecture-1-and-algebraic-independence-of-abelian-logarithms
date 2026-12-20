import Q484.SignedFull.SingleStageBasis25
import Q484.SignedFull.SingleStageStopped24
namespace Q484.HeightGrid
open Q484.Height Q484.Readout Q484.Stopping Q484.Scales Q484.Crystal Filter
open scoped Classical
theorem singleStageStoppedBasis25 {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    {k b : ℕ} (hb : 0 < b)
    (φ : ((Fin k → Col I J) → ℚ) →ₗ[ℚ] ℚ) :
    ∀ᶠ l : ℕ in atTop, ∀ (j : ℕ) (w : SingleCol I J → ℂ) (ε : ℕ → ℝ),
    0 < ε j →
    let h := pureCoordinates k w
    let V := fun t => equationSpace ℚ (stageForms (symmetryForms (Col I J) k)
      (diagonalTensor ℂ k h) (cutoff b l) ε t)
    let W := equationSpace ℚ (stageForms (symmetryForms (SingleCol I J) k) h (cutoff b l) ε j)
    let U := W ⊓ LinearMap.ker (φ.comp (diagonalTensor ℚ k))
    V (j+1) = V j → V j ⊓ LinearMap.ker φ < V j →
    U < W ∧ ∃ r : ℕ, ∃ v : Module.Basis (Fin r) ℤ (rationalLattice U),
      (∀ i a, |(v i).val a| ≤ (2:ℤ)^Scales.count b l j) ∧
      U = Submodule.span ℚ (Set.range fun i => fun a => ((v i).val a : ℚ)) := by
  filter_upwards [singleStageBasis25 hb φ,eventually_ge_atTop 1] with l hs hl
  intro j w ε hp h V W U stop drop
  have hc : 1 ≤ cutoff b l j := one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2)
  exact ⟨(singleStageStopped24 (h:=h) (H:=cutoff b l) (ε:=ε) (j:=j) hc hp φ stop drop).1,
    hs j w (cutoff b l) ε (fun _ hi => previous_cutoff hb hl hi)⟩
#print axioms singleStageStoppedBasis25
end Q484.HeightGrid
