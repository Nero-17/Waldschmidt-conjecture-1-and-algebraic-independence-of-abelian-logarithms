import Q484.HeightFull.RankStopSectionMatrixConstants
import Q484.HeightFull.RankStopActualField

namespace Q484.CompareFull.Split
open Q484.Scales Q484.Smooth Q484.Crystal Q484.HeightGrid Q484.Height Q484.Signed
open Q484.Tensor Q484.Perimeter Q484.Spectral Q484.Main Q484.Division
open Q484.Upper Q484.QuantTheta Q484.Readout Q484.Criterion
open Q484.Height.ComplexFactor Q484.Signed.Direct Matrix Filter
open NumberField IsDedekindDomain MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 3000000

theorem rankStopSectionPlane {I J : Type} {p : ℕ} [Fact p.Prime] {d : ℕ}
    {L K Cp : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field K] [Algebra L K]
    [NormedField Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p] Cp]
    (emb : K →+* Cp) (τ : K →ₐ[L] ℂ) (fields : ℕ → IntermediateField L K)
    [fin : ∀ i, FiniteDimensional L (fields i)]
    (n : ℂ) (hn : n ≠ 0) (ix : Fin d ≃ Col I J)
    (M : ℕ → Matrix (Fin d) (Fin d) ℂ) (D V : Matrix (Fin d) (Fin d) ℂ)
    (hMdef : ∀ i, M i = D) (inv : ∀ i, V * M i = 1)
    (seq : ℕ → ℕ) (grow : Tendsto seq atTop atTop) (r : ℕ)
    (x : MarkParam I J → ℚ_[p]) (f : MvPolynomial (MarkIndex I J) ℚ)
    (hf : aeval (projectMarks x) f = 0)
    (targets : Set ImageTarget) (targetsData : ∀ t ∈ targets, ProbeTargetData t)
    (ext : ∀ t ∈ targets, t.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary) :
    let place := markedPlace (emb.comp (algebraMap L K))
    let V₁ := V * Matrix.diagonal (fun i => (chosenColumnFactor n (ix i))⁻¹)
    Nonempty (PlanarInput (ProbeIndex δ)) ∧
    ∀ᶠ i in atTop,
    let F := ↥(fields i)
    letI : NumberField F := towerNumberField L (fields i)
    let Vplaces := ↥(primesOverFinset place (𝓞 F))
    let m := seq i
    let U := fun _ : Fin (2*r) => sectionMatrix n ix (M i)
    let D₁ := fun _ : Fin (2*r) => V₁
    let B₁ := (m:ℝ)
    (∀ a, D₁ a * U a = 1) ∧ 1 ≤ B₁ ∧
    (∀ a i j, ‖U a i j‖ ≤ B₁) ∧ (∀ a i j, ‖D₁ a i j‖ ≤ B₁) ∧
    B₁ ≤ (m:ℝ)^(1:ℝ) ∧ aeval (projectMarks x) f = 0 ∧
    Nonempty Vplaces ∧
    Nonempty (Vplaces × (MarkParam I J → Fin ((auxU (2*r) m)^100*m^3+1)) × (F →ₐ[L] ℂ)) ∧
    Nonempty (JetIndex d (jetOrder m)) := by
  intro place V₁
  refine ⟨⟨ordinary_planar_input targets targetsData ext flux seed⟩,?_⟩
  filter_upwards [rankStopSectionMatrixConstants n hn ix M D V hMdef inv seq grow] with i h
  intro F Vplaces m U D₁ B₁
  letI : NumberField F := towerNumberField L (fields i)
  letI : Nonempty Vplaces := rankStopActualOver (Base:=L) (F:=F) p emb
  obtain ⟨hi,hm,hM,hD⟩ := h
  obtain ⟨a,b,c,e,g,hf',_,prod,jet⟩ :=
    rankStopSectionConstants ((τ.comp (fields i).val).restrictScalars ℚ)
      (fun z : L => (τ.comp (fields i).val).commutes z) Vplaces r
      (sectionMatrix n ix (M i)) V₁ hi hm hM hD x f hf targets targetsData ext flux seed
  exact ⟨a,b,c,e,g,hf',inferInstance,prod,jet⟩
#print axioms rankStopSectionPlane
end Q484.CompareFull.Split
