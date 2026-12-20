import Q484.Spectral.N6CanonicalExtension
import Q484.Unnumbered.FirstChargeN6
import Q484.Spectral.N6SharedBoundary
import Q484.HeightFull.N6PlanePullback
import Q484.Unnumbered.FirstBoundaryN6
import Q484.TraceComplex.Paper
namespace Q484.Unnumbered
open Filter Q484.MovingCompare Q484.Scales Q484.ExtensionsFull Q484.Perimeter
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor
open Q484.Spectral Q484.Smooth Q484.Readout Q484.TraceComplex Real Q484.Unnumbered20
open scoped NumberField Classical
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem firstCanonicalN6
    {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (e power : ℕ) (c : ℝ) : ∃ C : ℕ,
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let scale := Q484.Scales.precision a (seq i) (D i)
    let radius := smoothR (seq i)

    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
    let u := (stage : ℝ)
    ∀ {F I H : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (A ρ m n N ℓ : ℕ)
    (hs : 0 < m*ℓ) (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (seq i:ℝ)^e)
    (hdim : 0 < Fintype.card (sliceData n m N ℓ))
    (hdims : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (stage:ℝ)/2)
    (ext : n6InjectiveExtension) (priced : n6PricedBoundary n6CompleteTargets)
    (flat : ∃ T ∈ n6CompleteTargets, ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y)
    (sizes : PackedWidths A (Fintype.card I) (Fintype.card H) (m*ℓ)
      (Fintype.card (sliceData n m N ℓ)) stage)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget) (hcap : budget ≤ (2:ℝ)^((seq i)^power))
    (fw : Q484.Local.complexBallApproximation F)

    (samples : SliceArray n m N ℓ F)
    (G : Ideal (𝓞 F)) (hG : G ≠ ⊥)
    (clear : ∀ i j, IdealClears G (readMatrix samples (i,j))) (heightBound : ℝ)
    (height : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm G / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (readMatrix samples (i,j))‖) ≤ heightBound)
    (hH : normalizedLogNorm G / Real.log 2 ≤ heightBound)
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (ReadIndex n m N ℓ))
    (hx : ∀ σ i j, X σ (i,j) = σ (readMatrix samples (i,j)))
    (Z : EuclideanSpace ℂ (ReadIndex n m N ℓ))
    (hz : ∀ i j, Z (i,j) = stationIdentity i j)
    (approx : ‖X σ₀ - Z‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z‖)
    (reps : Finset (F →ₐ[ℚ] ℂ))
    (hsep : ∀ σ, σ ∈ reps → conjEmbedding σ ∉ reps)
    (hbad : ¬represented reps σ₀)
    (w : ℝ) (hw : w * (Module.finrank ℚ F : ℝ) ≤ 2 * (reps.card : ℝ))
    (hOrig : heightBound ≤ (seq i:ℝ) * radius^c) (hw₀ : (D i : ℝ)^(-a) / 2 ≤ w)
    (imag : F) (himag : imag ^ 2 = -1)
    (model : ∀ σ, represented reps σ →
      RegisterModel H I n m N ℓ A digits ρ B budget
        ((2 : ℝ)^(-scale)) (samples.map σ)), False := by
  obtain ⟨C,run⟩ := firstChargeN6 paper hk ha e power c
  refine ⟨C,?_⟩
  filter_upwards [run] with i source
  intro stage scale radius digits B u F I H fF nf fI dI fH dH A ρ m n N ℓ hs hfield hdim hdims ext priced flat
  obtain ⟨data,_,terminal⟩ := n6SharedBoundary n6CompleteTargets n6CatTargets n6CatSubset n6CompleteData (n6CanonicalExtension ext) priced
  obtain ⟨plane⟩ := Q484.HeightFull.n6PlanePullback n6CompleteTargets n6CompleteData flat
  refine source (F:=F) (I:=I) (H:=H) A ρ m n N ℓ hs hfield hdim hdims n6CatTargets data plane n6CatTargets ?_ (fun _ h => h.2) terminal
  intro T hT S fin q
  exact ⟨T,hT,q,fun _ _ => rfl,fun _ _ _ _ => rfl⟩

#print axioms firstCanonicalN6
end Q484.Unnumbered
