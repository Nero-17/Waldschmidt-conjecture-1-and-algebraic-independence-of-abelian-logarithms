import Q484.QuantFull.GeometricLetters
import Q484.QuantFull.JointLetters
import Q484.QuantFull.MixedSectionFive
import Q484.QuantFull.MixedHeight
import Q484.QuantFull.AnalyticData
import Q484.QuantFull.PaperConstants
import Q484.QuantFull.AnalyticProduct
import Q484.QuantFull.IntegerProduct
import Q484.QuantFull.CommonSource
import Q484.QuantFull.PairedProduct
import Q484.QuantFull.SourceModel
import Q484.QuantFull.OrbitSourceShift
import Q484.QuantFull.StoppedShift
import Q484.Mixed.SelectedCoprime
import Q484.OneEquation.OrientedCost
import Q484.QuantFull.ProductComparison
namespace Q484.QuantTheta
open Q484.Mixed
open Q484.Division NumberField
open Q484.Main Q484.Geometry Q484.Readout Q484.Scales Q484.Stopping CategoryTheory Filter
open scoped CategoryTheory.MonObj

open Q484.CompareFull Q484.OnePlaceFull
open Q484.Main Q484.TraceNext
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField Matrix
open IsDedekindDomain
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384


open Q484.Stopping Q484.OneEquation
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} (E : VectorExtension A) (T I : Type)
  [Fintype T] [Fintype I] [Nonempty (I ⊕ T)] [DecidableEq I] [DecidableEq T]
  [CharZero L] [IsAlgClosed L] [AlgebraicGeometry.IsIntegral A.variety.left]
  [NumberField K] [IsGalois K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
theorem geometricSectionFive (milne : A.MilneFiniteFlat)
    {c₂ : ℕ} (hc : 0 < c₂) (R : E.points × Additive (T → Kˣ))
    (dense : DenseRange (fun n : ℤ => pointSupport A.variety
      (n • E.project (fieldSource K) R.1).toMul))
    (tors powers : Subgroup Kˣ) (a b₂ : T → Kˣ) (hb : ∀ i, b₂ i ∈ powers)
    (hind : ∀ m : T → ℤ, (∏ i, a i ^ m i) ∈ tors ⊔ powers → m = 0)
    (k₀ : ℕ) (hk : 0 < k₀) (units : R.2.toMul = fun i => (a i / b₂ i) ^ k₀)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (hgood : milneMarkedField (A := A) L (E.project _ R.1) S)
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (u₀ v : I ⊕ T → ℂ)
    (hu : complexProductExp expE u₀ =
      vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ) (vectorMarked E T R))
    (cd : SchemeRemond E T R c₂ L)
    {d : ℕ} (index : Fin d ≃ Letter (I ⊕ T))
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (σ : K →ₐ[ℚ] Cp) {x₀ : I ⊕ T → Cp} (mem : ∀ i, x₀ i ∈ closure (Set.range σ))
    (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (hw₀ : ∀ a ∈ v₀, ‖σ (a:K)‖ < 1)
    {r₀ d₀ : ℕ} {E₁ : ℝ} (hi : AlgebraicIndependent ℚ x₀)
    (hnorm : ∀ a : ℤ, ‖(a : Cp)‖ = (padicNorm p (a : ℚ) : ℝ))
    (hr₀ : 2 ≤ r₀) (hd₀ : 0 < d₀)
    (he : criticalExponent (Fintype.card (I ⊕ T)) (d₀*r₀) < E₁)
    (imag : K) (himag : imag^2 = -1)
    (hdim : 0 < d)
    (τ : ℂ) (hτ : τ ≠ 0) (U : Matrix (I ⊕ T) (I ⊕ T) ℂ) (hU : U.det ≠ 0)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)
    (C uMin tMin bMin zMin : ℝ)
    (supply :
    let u := max 46 uMin
    let T₁ := max 49 tMin
    let b := max 43 bMin
    let z := paperZ (Fintype.card (I ⊕ T) * (d₀*r₀)) u b zMin
    ∀ seq : QuantitativeInput (d₀*r₀) (stoppingDimension (Fintype.card (I ⊕ T)) (d₀*r₀)) E₁ x₀, seq.SmallValue →
    ∀ (A₁ : ℝ), 1 ≤ A₁ → 4*((stoppingDimension (Fintype.card (I ⊕ T)) (d₀*r₀)):ℝ) ≤ A₁*(Real.log 2/40) →

    ∀ b₁ : ℕ, 1 ≤ b₁ → Fintype.card (Fin (Fintype.card (I ⊕ T) * (d₀*r₀)) → Letter (I ⊕ T)) ≤ b₁ →
    ∀ C₁ : ℝ, 0 < C₁ → ScaleBound b₁ (stoppingDimension (Fintype.card (I ⊕ T)) (d₀*r₀)) C₁ →
    ∀ stage q M : ℕ → ℕ, Stopped seq A₁ C₁ τ U v p stage q M →
    let n := Fintype.card (I ⊕ T) * (d₀*r₀)
    let N := fun i => M i ^ n
    let P := fun i => primeWindowSet ⌊seq.powerStage A₁ i (stage i)⌋₊
    let e := Fintype.card I ^ 2 + Fintype.card I + 1 + Fintype.card T
    ∀ W : Finset ℕ, (∀ q ∈ W, Nat.Prime q) → ∀ F : ℕ → IntermediateField K L,
    ∀ _nf : ∀ r, NumberField (F r), ∀ _fin : ∀ r, FiniteDimensional K (F r),
      (∀ r, Normal K (F r)) → ∀ Q : ∀ r, vectorPoints E T (F r),
    ∀ g : ∀ r, (F r ≃ₐ[K] F r) → (Matrix (Fin d) (Fin d) (ZMod (N r)))ˣ,
    ∀ (point : ∀ i w, I ⊕ T → receiveField (F i) p v₀ w)
      (lift : ∀ i w, receiveField (F i) p v₀ w →+* Cp),
    (∀ i w x, ‖lift i w x‖ = ‖x‖) → (∀ i w j, lift i w (point i w j) = x₀ j) →
    (∀ i w a, lift i w (algebraMap (F i) (receiveField (F i) p v₀ w) (algebraMap K (F i) a)) = σ a) →
    let k := Fintype.card (I ⊕ T) * (d₀*r₀)
    let rows := fun n => powerForms k τ U v C₁ (seq.powerStage A₁ n ((stoppingDimension (Fintype.card (I ⊕ T)) (d₀*r₀))-1)) (seq.powerStage A₁ n) (stage n)
    ∀ j w : ℕ, j < (stoppingDimension (Fintype.card (I ⊕ T)) (d₀*r₀)) → w ≤ (stoppingDimension (Fintype.card (I ⊕ T)) (d₀*r₀))-j →
    (∃ᶠ n in atTop, stage n = j ∧ Module.finrank ℂ (equationSpace ℂ (rows n)) = w) →
    ∀ β lam : ℝ, 0 < β → β < 1 → 0 < lam → lam*β < exponent d k →
    let D := fun n => ⌈stageD β lam (seq.powerStage A₁ n (stage n))⌉₊
    PaperScale M D →
    (∀ b : ℝ, 0 < b → ∀ᶠ n in atTop,
      ‖MvPolynomial.aeval x₀ (MvPolynomial.map (algebraMap ℤ ℚ) (seq.f n))‖ ≤
        (2:ℝ)^(-40*((M n:ℝ)*(D n:ℝ)^b))) →
    ∀ accuracy : ℝ, 0 < accuracy →
    ∃ K₀ EMin gridMin CMin : ℝ,
    let E₀ := paperE z accuracy EMin
    let cGrid := max (b+2) gridMin
    let C₀ := paperC E₀ accuracy cGrid CMin
    ∀ᶠ i in atTop, stage i = j → Module.finrank ℂ (equationSpace ℂ (rows i)) = w →
    ¬ p ∣ N i → (2:ℝ)^(-40*((M i:ℝ)*(D i:ℝ)^b)) ≥
      ‖MvPolynomial.aeval x₀ (MvPolynomial.map (algebraMap ℤ ℚ) (seq.f i))‖ →
    ∀ [NeZero (N i)] [IsGalois K (F i)] [Fintype (F i ≃ₐ[K] F i)],
    letI := vectorAction E T (F i)
    N i • Q i = vectorMarked E T R →
    vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
      (vectorTower E T (F i) L (Q i)) = complexProductExp expE ((N i : ℂ)⁻¹ • u₀) →
    ∀ label : (I ⊕ T → ZMod (N i)) →+ vectorPoints E T (F i),
    (∀ x, vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
      (vectorTower E T (F i) L (label x)) = periodValue (complexProductExp expE) (N i) x) →
    ∀ (hinj : Function.Injective label)
      (honto : ∀ y, N i • y = 0 → ∃ x, label x = y)
      (hfixed : ∀ gal₀ : F i ≃ₐ[K] F i, vectorAct E T gal₀ (N i • Q i) = N i • Q i),
    (∀ gal₀, g i gal₀ = reindexUnit index (globalLetter label hinj honto (Q i) hfixed gal₀)) →
    (Module.finrank ℚ (F i) : ℝ) + Q484.Division.rootDiscr (F i) ≤ (M i : ℝ)^(k*(e+1)+1) →
    ∀ σ₀ : F i →ₐ[ℚ] ℂ, (∀ x : F i, σ₀ x = algebraMap L ℂ (x : L)) →
    ∀ ζ : F i, σ₀ ζ = ZMod.stdAddChar (1 : ZMod (N i)) → ζ ^ N i = 1 →
    GeometricLetters (∀ w : (I ⊕ T) → ℂ, ∀ l ∈ equationSpace ℂ (rows i),
      tensorShear k w l ∈ equationSpace ℂ (rows i))
      seq K M D d p index E₀ z K₀ C₀ accuracy b cGrid u T₁ C i
        (F i) v₀ (point i) τ U v (g i) σ₀ ζ label hinj honto (Q i) hfixed) :
    ExactHeightMeasure x₀ (d₀*r₀) E₁ ∧ IntegralMeasure x₀ (d₀*r₀) E₁ ∧ FieldMeasure x₀ r₀ d₀ E₁ := by
  apply mixedSectionFive E T I milne hc R dense tors powers a b₂ hb hind k₀ hk units
    S hS hgood expE onto ker u₀ v hu cd index σ mem v₀ hw₀ hi hnorm hr₀ hd₀ he imag himag hdim
    τ hτ U hU flux seed ball C uMin tMin bMin zMin
  intro u T₁ b z seq hs A₁ hA hsize b₁ hb₁ hcard C₁ hC₁ hC stage q M stop n N P e
  intro W hW F nf fin normal Q g tower point lift isom hpoint hbase k rows j w hj hw freq
  intro β lam hβ hβ' hl hg D scale prime fields small accuracy hpos
  letI : ∀ i, NumberField (F i) := nf
  letI : ∀ i, FiniteDimensional K (F i) := fin
  obtain ⟨K₀,EMin,gridMin,CMin,raw⟩ := supply seq hs A₁ hA hsize b₁ hb₁ hcard C₁ hC₁ hC
    stage q M stop W hW F nf fin normal Q g point lift isom hpoint hbase j w hj hw freq
    β lam hβ hβ' hl hg scale small accuracy hpos
  refine ⟨K₀,EMin,gridMin,CMin,?_⟩
  intro E₀ cGrid C₀
  obtain ⟨_,_,oriented⟩ := fields
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num : (0:ℝ) < 43) (le_max_left _ _)
  refine (freq.and_eventually (tower.and (oriented.and (prime.and ((small b hbpos).and raw))))).mono ?_
  rintro i ⟨⟨hj',hw'⟩,⟨_,_,_,hQ,hdiv,_,hn,labels⟩,⟨bound,σ₀,hσ₀,_,roots⟩,hp,hsmall,run⟩
  letI : NeZero (N i) := ⟨hn.ne'⟩
  letI := normal i
  letI : IsGalois K (F i) := ⟨⟩
  letI := Fintype.ofFinite (F i ≃ₐ[K] F i)
  letI := vectorAction E T (F i)
  obtain ⟨label,hlab,hinj,honto,hfixed,hg',_⟩ := labels
  obtain ⟨ζ,hζ,hroot⟩ := roots
  have both := run hj' hw' hp hsmall hQ hdiv label hlab hinj honto hfixed hg' bound σ₀ hσ₀ ζ hζ hroot
  exact ⟨hj',hw',inferInstance,jointLetters _ seq K M D d p index E₀ z K₀ C₀ accuracy b cGrid u T₁ C i
    (F i) v₀ (point i) τ U v (g i) σ₀ ζ
    (geometricLetters _ seq K M D d p index E₀ z K₀ C₀ accuracy b cGrid u T₁ C i
      (F i) v₀ (point i) τ U v (g i) σ₀ ζ label hinj honto (Q i) hfixed hg' hτ hU both)⟩

#print axioms geometricSectionFive
end Q484.QuantTheta
