import Q484.HeightFull.ChosenTowerInputs
import Q484.HeightFull.RankStopActualPlace
import Q484.Perimeter.FlatLaw

namespace Q484.CompareFull.Split
open Q484.Scales Q484.Smooth Q484.Crystal Q484.HeightGrid Q484.Height Q484.Signed
open Q484.Tensor Q484.Perimeter Q484.Spectral Q484.Main Q484.Division
open Q484.Upper Q484.QuantTheta Q484.Readout Q484.Criterion
open NumberField IsDedekindDomain MvPolynomial
open scoped Classical

theorem rankStopSectionJet (d m : ℕ) (hm : 1 ≤ (m : ℝ)) :
    Nonempty (JetIndex d (jetOrder m)) := by
  have h : 0 < jetOrder m := by
    unfold jetOrder
    exact Nat.ceil_pos.mpr (mul_pos (lt_of_lt_of_le zero_lt_one hm) (pow_pos (smoothR_pos m) _))
  exact ⟨⟨fun _ => 0, by simpa [Q484.Smooth.jetDegree] using h⟩⟩

theorem rankStopSectionConstants {I J : Type} {p : ℕ} [Fact p.Prime]
    {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F]
    [Algebra L ℂ] [Algebra L F]
    (τ : F →ₐ[ℚ] ℂ) (hτ : ∀ a : L, τ (algebraMap L F a) = algebraMap L ℂ a)
    (V : Type) [Nonempty V] (r : ℕ) {d m : ℕ}
    (M D : Matrix (Fin d) (Fin d) ℂ) (inv : D * M = 1)
    (hm : 1 ≤ (m : ℝ)) (hM : ∀ i j, ‖M i j‖ ≤ (m : ℝ))
    (hD : ∀ i j, ‖D i j‖ ≤ (m : ℝ))
    (x : MarkParam I J → ℚ_[p]) (f : MvPolynomial (MarkIndex I J) ℚ)
    (hf : aeval (projectMarks x) f = 0)
    (targets : Set ImageTarget) (targetsData : ∀ t ∈ targets, ProbeTargetData t)
    (ext : ∀ t ∈ targets, t.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary) :
    let U := fun _ : Fin (2*r) => M
    let D₁ := fun _ : Fin (2*r) => D
    let B₁ := (m:ℝ)
    (∀ a, D₁ a * U a = 1) ∧ 1 ≤ B₁ ∧
    (∀ a i j, ‖U a i j‖ ≤ B₁) ∧ (∀ a i j, ‖D₁ a i j‖ ≤ B₁) ∧
    B₁ ≤ (m:ℝ)^(1:ℝ) ∧ aeval (projectMarks x) f = 0 ∧
    Nonempty (PlanarInput (ProbeIndex (fun _ => 0))) ∧
    Nonempty (V × (MarkParam I J → Fin ((auxU (2*r) m)^100*m^3+1)) × (F →ₐ[L] ℂ)) ∧
    Nonempty (JetIndex d (jetOrder m)) := by
  refine ⟨fun _ => inv,hm,fun _ => hM,fun _ => hD,by simp,hf,
    ⟨ordinary_planar_input targets targetsData ext flux seed⟩,?_,rankStopSectionJet d m hm⟩
  exact rankStopActualProduct τ hτ V (MarkParam I J) _

#print axioms rankStopSectionJet
#print axioms rankStopSectionConstants
end Q484.CompareFull.Split

