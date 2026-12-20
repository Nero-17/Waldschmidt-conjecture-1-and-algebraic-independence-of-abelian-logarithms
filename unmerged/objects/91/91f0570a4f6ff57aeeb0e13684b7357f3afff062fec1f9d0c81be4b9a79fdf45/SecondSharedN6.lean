import Q484.Unnumbered20.SecondPaperEnvN6
import Q484.Spectral.N6SharedBoundary
import Q484.HeightFull.N6PlanePullback
import Q484.Unnumbered20.SecondEnvelopeN6
import Q484.Unnumbered20.SecondChargeN6
import Q484.TraceFull.OriginalFrob
import Q484.TraceFull.Original
open Q484.Local
open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192


open Q484.Perimeter
open NumberField Q484.Division
theorem secondSharedN6
    {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C e : ℕ)
    (fieldBound E countBound : ℝ) (hE : 0 ≤ E) :
    ∃ β : ℝ, 0 < β ∧
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let t := stage^100
    let q := upperQ a (seq i) (D i)

    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
    let u := (stage : ℝ)
    ∀ {F L I H : Type} [Field F] [NumberField F] [Fintype L] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (A ρ m n N ℓ : ℕ)
    (hs : 0 < m*ℓ) (hu : 40 ≤ (stage : ℝ))
    (targets complete : Set ImageTarget) (sub : targets ⊆ complete)
    (dc : ∀ T ∈ complete, InjectivePlacementN6 T)
    (flat : ∃ T ∈ complete, ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y)
    (ext : n6SpectralExtension complete targets)
    (cat : ∀ T ∈ targets, ∃ _m : MetricSpace T.Y, CompleteSpace T.Y ∧ Nonempty T.Y ∧
      (∀ u v, T.dist u v = dist u v) ∧
      ∀ u v : T.Y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ w : T.Y, ∀ a : T.Y,
        dist w a ^ 2 ≤ (1-t)*dist u a ^ 2 + t*dist v a ^ 2 - t*(1-t)*dist u v ^ 2) (priced : n6PricedBoundary complete)
    (sizes : PackedWidths A (Fintype.card I) (Fintype.card H) (m*ℓ)
      (Fintype.card (sliceData n m N ℓ)) stage)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget) (hB : budget + 2 / (2 : ℝ)^digits ≤ B)
    (hd : budget ≤ 2^digits)
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (scale : ℝ)
    (prime : ℕ) [Fact prime.Prime]
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(prime : ℤ)}))
    (hf : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ fieldBound*(seq i:ℝ)^e)
    (hl : (Fintype.card L:ℝ) ≤ (2:ℝ)^(countBound*u))
    (hc : Fintype.card (Row m ℓ × Col n m N ℓ) ≤ 2^(3*stage))
    (htall : (seq i:ℝ) ≤ scale) (hq : (q:ℝ) ≤ scale)
    (height : ℝ) (hh : height ≤ scale * smoothR (seq i)^E)
    (radius : ℝ) (heqr : radius = smoothR (seq i))
    (hw : (2 : ℝ)^(scale * radius^(β + 0 + 2)) + 2 / (2 : ℝ)^digits ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + 0 + 2)) ≤ 2^digits)
    (fw : Q484.Local.complexBallApproximation F)
    (imag : F) (himag : imag ^ 2 = -1)
    (hplaces : ∀ v ∈ places, v.IsMaximal)
    (raw : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) → F)
    (sample : Ideal (𝓞 F) → L → SliceArray n m N ℓ F)
    (sampleEnv : ∀ v ∈ places, ∀ i, jointEnvelope
      (fun z => ∃ j, readMatrix (sample v i) j = z) (height * Real.log 2))
    (M : ℝ) (hm : M = Real.sqrt (Fintype.card (Row m ℓ × Col n m N ℓ)) * (2:ℝ)^height)
    (hx : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, ‖σ (sample v i a b)‖ ≤ M)
    (exponent : ℝ) (higher : β + 0 + 3 < exponent)
    (model : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ), 
      RegisterModel H I n m N ℓ A digits ρ B budget
        ((2 : ℝ) ^ (-(scale * radius ^ exponent))) ((sample v i).map σ))
    (a₀ : ℝ)
    (powers : Ideal (𝓞 F) → ℕ) (nonzero : ∀ v ∈ places, v ≠ ⊥)
    (K : ↥places → Type) [∀ v, NormedField (K v)] (embed : ∀ v, F →+* K v)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1)
    (b : ↥places → 𝓞 F) (hb : ∀ v, b v ∈ v.val ^ powers v.val)
    (hP : ∀ v, 1 ≤ ‖embed v (algebraMap (𝓞 F) F (b v))‖ * (2 : ℝ) ^ (scale / 3))
    (original : Matrix (Row m ℓ) (Col n m N ℓ) F)
    (hA : ∀ j, raw j = ∏ k, original (j.1 k) (j.2 k)) (H₀ : ℝ)
    (env : Q484.Local.jointEnvelope (fun z => ∃ i j, original i j = z) H₀)
    (cost : discCost (enlargedIdeal q places powers) + t * (H₀ / Real.log 2) ≤ -(q : ℝ))
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (target : Matrix (Row m ℓ) (Col n m N ℓ) ℝ)
    (href : ∀ j : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)),
      (identityPower (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t ∘
        streamEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t) j =
        ∏ k, target (j.1 k) (j.2 k))
    (hentry : ∀ r d, ‖(target r d : ℂ)‖ ≤ 1)
    (X : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (Row m ℓ × Col n m N ℓ))
    (hX : ∀ σ r d, X σ (r,d) = σ (original r d))
    (Z : EuclideanSpace ℂ (Row m ℓ × Col n m N ℓ))
    (hZ : ∀ r d, Z (r,d) = (target r d : ℂ))
    (B₀ : ℝ) (hB₀ : 1 ≤ B₀) (size : ∀ σ, ‖X σ‖ ≤ B₀)
    (approx : ‖X σ₀ - Z‖ ≤ (2:ℝ)^(-(u^400)) * ‖Z‖)
    (charge : Real.sqrt (Fintype.card ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ))) *
        (t * ((2:ℝ)^(-(u^400)) * ‖Z‖) * (1 + (2:ℝ)^(-(u^400)) * ‖Z‖) ^ t) +
      Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
        (Real.sqrt (Fintype.card ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ))) * B₀ ^ t) ≤ a₀)
    (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (inside : ∀ v, ∀ x : F, ‖embed v x‖ ≤ 1 → x ∈ nodeRing F v.val)
    (hqP : (q : ℝ) ≤ 2 * scale / 3)
    (htwo : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖embed v ((2 : F) ^ q)‖)
    (coeff : ∀ v, L → K v)
    (fit : ∀ v j, ‖embed v (raw j) - ∑ i, coeff v i * embed v
      (∏ k : Fin t, readMatrix (sample v.val i) (j.1 k, j.2 k))‖ ≤ (2 : ℝ) ^ (-scale))
    (ha₀ : a₀ ≤ (2:ℝ)^(-(u^380))), False := by
  obtain ⟨β,hβ,run⟩ := second_paper_envN6 paper hk ha C e fieldBound E countBound hE
  refine ⟨β,hβ,?_⟩
  filter_upwards [run] with i source
  intro stage t q digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu targets complete sub dc flat ext cat priced
  obtain ⟨data,_,terminal⟩ := n6SharedBoundary complete targets sub dc ext priced
  obtain ⟨plane⟩ := Q484.HeightFull.n6PlanePullback complete dc flat
  refine source (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu targets data plane targets ?_ cat terminal
  intro T hT S fin q
  exact ⟨T,hT,q,fun _ _ => rfl,fun _ _ _ _ => rfl⟩

#print axioms secondSharedN6
end Q484.Unnumbered20
