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
theorem sectionFive (milne : A.MilneFiniteFlat)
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
    (v : I ⊕ T → ℂ)
    (hu : complexProductExp expE v =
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
    (∀ᶠ r in atTop, Module.finrank K (F r) ≤ N r ^ e ∧
    unramifiedOutside K (F r) (W ∪ (N r).primeFactors) ∧
    (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤
      divisionBoundConstant K W * (N r : ℝ) ^ (e + 1) ∧
    N r • Q r = vectorMarked E T R ∧
    vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
      (vectorTower E T (F r) L (Q r)) = complexProductExp expE ((N r : ℂ)⁻¹ • v) ∧
    (∀ t : Lˣ, t ^ N r = 1 → ∃ a₀ : (F r)ˣ,
      Units.map (algebraMap (F r) L).toMonoidHom a₀ = t) ∧
    0 < N r ∧ ∀ [NeZero (N r)],
    letI := vectorAction E T (F r)
    ∃ label : (I ⊕ T → ZMod (N r)) →+ vectorPoints E T (F r),
      (∀ w, vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ) (vectorTower E T (F r) L (label w)) =
        periodValue (complexProductExp expE) (N r) w) ∧
      ∃ (hi : Function.Injective label)
        (ho : ∀ y, N r • y = 0 → ∃ w, label w = y)
        (hf : ∀ g : F r ≃ₐ[K] F r, vectorAct E T g (N r • Q r) = N r • Q r),
      (∀ σ₁, g r σ₁ = reindexUnit index (globalLetter label hi ho (Q r) hf σ₁)) ∧
      ∀ ℓ : ↥(P r), ∀ hd : ℓ.val ∣ N r, ∀ w : I ⊕ T → ℤ,
        ∃ σ₁ : F r ≃ₐ[K] F r, ∀ m : ℕ, ∀ z : (Fin m → Letter (I ⊕ T)) → ZMod ℓ.val,
          galOrdered hd label hi ho (Q r) hf m σ₁ z =
            ((intTensorShear m w).map (Int.castRingHom (ZMod ℓ.val))).mulVec z) →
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
    (∀ᶠ i in atTop, ¬ p ∣ N i) →
    (∃ im : K, im ^ 2 = -1 ∧ ∀ᶠ i in atTop,
      (Module.finrank ℚ (F i) : ℝ) + Q484.Division.rootDiscr (F i) ≤ (M i : ℝ)^(k*(e+1)+1) ∧
      ∃ σ₀ : F i →ₐ[ℚ] ℂ, (∀ x : F i, σ₀ x = algebraMap L ℂ (x : L)) ∧
        σ₀ (algebraMap K (F i) im) = Complex.I ∧
        ∀ [NeZero (N i)], ∃ ζ : F i, σ₀ ζ = ZMod.stdAddChar (1 : ZMod (N i)) ∧ ζ ^ N i = 1) →
    (∀ b : ℝ, 0 < b → ∀ᶠ n in atTop,
      ‖MvPolynomial.aeval x₀ (MvPolynomial.map (algebraMap ℤ ℚ) (seq.f n))‖ ≤
        (2:ℝ)^(-40*((M n:ℝ)*(D n:ℝ)^b))) →
    ∀ accuracy : ℝ, 0 < accuracy →
    ∃ K₀ EMin gridMin CMin : ℝ,
    let E₀ := paperE z accuracy EMin
    let cGrid := max (b+2) gridMin
    let C₀ := paperC E₀ accuracy cGrid CMin
    ∃ᶠ n in atTop, stage n = j ∧ Module.finrank ℂ (equationSpace ℂ (rows n)) = w ∧
    ∃ nz : NeZero (N n), letI := nz
    CommonSource (k:=k) (d:=d) (m:=M n) (F:=↥(F n)) K seq.θ (D n) K₀ C₀
        (u-1) T₁ C (g n) ((periodDiagonal τ U * jetMatrix v).submatrix index index)ᵀ ∧
    ((∀ w : (I ⊕ T) → ℂ, ∀ l ∈ equationSpace ℂ (rows n), tensorShear k w l ∈ equationSpace ℂ (rows n)) →
      AnalyticData seq K M D d p index E₀ z K₀ C₀ accuracy b cGrid u T₁ C n
        (F n) v₀ (point n) τ U v (g n))) :
    ExactHeightMeasure x₀ (d₀*r₀) E₁ ∧ IntegralMeasure x₀ (d₀*r₀) E₁ ∧ FieldMeasure x₀ r₀ d₀ E₁ := by
  let k := Fintype.card (I ⊕ T) * (d₀*r₀)
  let u := max 46 uMin
  let T₁ := max 49 tMin
  let b := max 43 bMin
  let z := paperZ k u b zMin
  run_tac do dbg_trace "LP_TACTIC 158"
  obtain ⟨hz,hk₁,hT,hu₀,huz,hb₀,hzb,_⟩ := paperBefore k uMin tMin bMin zMin
  run_tac do dbg_trace "LP_TACTIC 159"
  rcases heightOrAnalytic E T I milne hc R dense tors powers a b₂ hb hind k₀ hk units
    S hS hgood expE onto ker v hu cd index σ mem v₀ hw₀ hi hnorm hr₀ hd₀ he imag himag hdim z hz hk₁
    flux seed u T₁ C hT hu₀ huz ball with done | ⟨seq,hs,run⟩
  · exact done
  let t := stoppingDimension (Fintype.card (I ⊕ T)) (d₀*r₀)
  let A₁ := max 1 (4*(t:ℝ)/(Real.log 2/40))
  run_tac do dbg_trace "LP_TACTIC 165"
  have hsize : 4*(t:ℝ) ≤ A₁*(Real.log 2/40) :=
    (div_le_iff₀ (by positivity : 0 < Real.log 2/40)).mp (le_max_right _ _)
  let b₁ := max 1 (Fintype.card (Fin k → Letter (I ⊕ T)))
  run_tac do dbg_trace "LP_TACTIC 168"
  obtain ⟨C₁,hC₁,hC,stage,q,M,stop,W,hW,F,nf,hF,hn,Q,g,tower,point,lift,isom,hpoint,hbase,
    j,w,hj,hw,freq,β,lam,hβ,hβ',hl,hg,scale,prime,fields,small,accuracy,hpos,avoid⟩ :=
    run A₁ (le_max_left _ _) hsize τ hτ U hU b₁ (le_max_left _ _) (le_max_right _ _)
  run_tac do dbg_trace "LP_TACTIC 171"
  letI : ∀ i, NumberField (F i) := nf
  run_tac do dbg_trace "LP_TACTIC 172"
  letI : ∀ i, FiniteDimensional K (F i) := hF
  run_tac do dbg_trace "LP_TACTIC 173"
  obtain ⟨K₀,EMin,gridMin,CMin,frequent⟩ := supply seq hs A₁ (le_max_left _ _) hsize b₁
    (le_max_left _ _) (le_max_right _ _) C₁ hC₁ hC stage q M stop W hW F nf hF hn Q g tower point lift
    isom hpoint hbase j w hj hw freq β lam hβ hβ' hl hg scale prime fields small accuracy hpos
  let E₀ := paperE z accuracy EMin
  let cGrid := max (b+2) gridMin
  let C₀ := paperC E₀ accuracy cGrid CMin
  run_tac do dbg_trace "LP_TACTIC 179"
  obtain ⟨hE₀,hC₀,hbc,_⟩ := paperAfter z b accuracy EMin gridMin CMin
  run_tac do dbg_trace "LP_TACTIC 180"
  obtain ⟨i,⟨hstage,_,nz,src,recv⟩,hi'⟩ :=
    (frequent.and_eventually (avoid E₀ K₀ C₀ hE₀ hC₀ b cGrid hb₀ hzb hbc)).exists
  run_tac do dbg_trace "LP_TACTIC 182"
  letI := nz
  run_tac do dbg_trace "LP_TACTIC 183"
  letI := hn i
  run_tac do dbg_trace "LP_TACTIC 184"
  letI : IsGalois K (F i) := ⟨inferInstance,inferInstance⟩
  run_tac do dbg_trace "LP_TACTIC 185"
  letI := vectorAction E T (F i)
  run_tac do dbg_trace "LP_TACTIC 186"
  obtain ⟨_,_,_,_,_,_,both,deny⟩ := hi' hstage
  let D := fun n => ⌈stageD β lam (seq.powerStage A₁ n (stage n))⌉₊
  run_tac do dbg_trace "LP_TACTIC 188"
  exact (noAnalyticData seq K M D d p index E₀ z K₀ C₀ accuracy b cGrid u T₁ C i
    (F i) v₀ (point i) τ U v (g i) (recv (both src).1) deny).elim

#print axioms sectionFive
end Q484.QuantTheta
