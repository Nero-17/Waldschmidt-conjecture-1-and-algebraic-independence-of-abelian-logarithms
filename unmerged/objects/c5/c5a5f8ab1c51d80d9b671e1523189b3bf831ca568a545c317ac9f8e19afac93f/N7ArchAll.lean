import Q484.HeightFull.N7ArchGridsAll
import Q484.HeightFull.N6HallArchAnchor
import Q484.HeightFull.N6DoubleFromAnalytic
import Q484.SingleCrystal.ChainNodeArchGridsFamily
import Q484.SingleCrystal.ChainNodeCommonArchTransfer
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Q484.Height.MarkedProjection
open Q484.Local Q484.Division WeierstrassCurve.Affine NumberField Finset IsDedekindDomain
open Q484.Upper Q484.AddChange Q484.Height.ComplexFactor
open scoped Classical NumberField
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] {d : ℕ}
local notation "WindowLabels" => (upperMarks (I:=I))
local notation "NoLabels" => (fun _ : Fin 2 => Empty)
local notation "Blk" => CurveBoxBlock I
local notation "Idx" => I ⊕ (Bool × Fin 2)


open Q484.Height.MarkedUnit Real
attribute [local instance] modeLabelsFintype


open Q484.HeightGrid Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Projection.ProjectiveChart
open AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 50000

open Q484.FourierCut Q484.HeightComplex Q484.HeightGrid.Direct Q484.Signed Q484.Signed.Direct
open Matrix MvPolynomial MarkedArchClassical Q484.Curve Q484.Main
theorem n7ArchAll {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (M₀ M₁ : ManyNodeVectorModel K) (g₂ g₃ : Bool → K)
    (deg₀ : M₀.E.degree = 1) (deg₁ : M₁.E.degree = 1)
    (family₀ : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M₀.E M₀.e M₀.s M₀.c (g₂ false))
    (data : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; MarkedArchClassical M₁.E M₁.e M₁.s M₁.c (g₂ true))
    (norm : ∀ σ : K →+* ℂ, letI := σ.toAlgebra
      0 < ((data σ).periods.a / (data σ).periods.b).im ∧
      (data σ).X = FW.wp (data σ).periods ∧
      ∀ z, (data σ).S z ≠ 0 → HasDerivAt (data σ).ζ (-(data σ).X z) z)
    {B : Type} [AddCommGroup B] [Fintype (PairIndex I)] {N : ℕ} [NeZero N]
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (β : killedBy N B ≃+ ZMod N × ZMod N) (row col : PairIndex I → I)
    (Rvec : I → M₁.E.points) (qm : ∀ i, WindowLabels i → M₁.A.points)
    (hqm : ∀ i k, qm i k ≠ 0) :
    let family₁ := fun σ : K →ₐ[ℚ] ℂ => data σ.toRingHom
    let A₀ := M₀.A.pointsOver F
    let A₁ := M₁.A.pointsOver F
    ∀
    (φ₀ : A₀ →+ Point ((markedShort (g₂ false) (g₃ false)).baseChange F))
    (φ₁ : A₁ →+ Point ((markedShort (g₂ true) (g₃ true)).baseChange F))
    (inj₀ : Function.Injective φ₀) (inj₁ : Function.Injective φ₁)

    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₀.e ⁻¹ᵁ U K 2, pivotRatios M₀.e 2 z hy = ![x,y,1])
    (compat₁ : ∀ z x y h, φ₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])

    (a mark : ∀ i, WindowLabels i → A₁)
    (_ha : ∀ i k, a i k = M₁.E.project _ (restrictPoints M₁.E.total (fieldPointArrow K F) (Rvec i)))
    (_hm : ∀ i k, mark i k = restrictPoints M₁.A.variety (fieldPointArrow K F) (qm i k)),
    ∀ {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I))
      {U₀ : Type} {R : ℝ}
      (ok : (Fin d → ZMod N) → Prop)
      (keep : Multiplicative (Fin d → ZMod N) → Prop)
      (except : U₀ → Finset (Multiplicative (Fin d → ZMod N)))
      (hnum : ∀ u, (except u).card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N)))
      (hkeep : ∀ u y, y ∉ except u → ok y.toAdd ∧ keep y),
    ∃ r : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N), (∀ ρ : F →ₐ[ℚ] ℂ,
    let σ := ρ.toRingHom.comp (algebraMap K F)
    letI := σ.toAlgebra
    let U := (twistPeriods (data σ).Λ (data σ).quasi).adjugate
    ∃ hτ : U.det ≠ 0,
    let Ω := canonicalFrame U hτ
    (∀ v : ℤ × ℤ, Ω (v.1,v.2) = ((data σ).Λ v,(data σ).quasi v)) ∧
    U.det = twistTau ∧
    ∀ u, (except u).card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
    ∀ (β' : killedBy N B ≃+ ZMod N × ZMod N)
      (y : Multiplicative (Fin d → ZMod N)), y ∉ except u →
      let w := y.toAdd ∘ idx.symm
      (ok y.toAdd ∧ keep y) ∧
      let w' := chosenBasisChange β β' (r ρ) w
      (∀ i, chosenGeneratorBase β' w' i = chosenGeneratorBase β w i) ∧
      (∀ j, ρ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
        Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) *
          (2 * Real.pi * Complex.I / (N:ℂ)))) ∧
      ∀ (x : MarkParam I (PairIndex I) → ℂ) (n : ℂ) (hn : n ≠ 0),
      twistTau • markedIncrementMatrix row col x n hn Ω U hτ =
        samplePeriodMatrix I (PairIndex I) U *
          (chosenTransportMatrix row col F).map (eval₂Hom ρ.toRingHom x)) ∧
    ∀ ρ : F →ₐ[ℚ] ℂ,
    let inc := algebraMap K F
    let σ := (ρ.toRingHom.comp inc).toRatAlgHom
    let src₀ := fun σ : K →ₐ[ℚ] ℂ => letI := σ.toRingHom.toAlgebra; M₀.archSource (family₀ σ)
    let src₁ := fun σ : K →ₐ[ℚ] ℂ => letI := σ.toRingHom.toAlgebra; M₁.archSource (family₁ σ)
    let anchors := fun (σ : K →ₐ[ℚ] ℂ) (i : I) => letI := σ.toRingHom.toAlgebra; M₁.archAnchor (family₁ σ) (Rvec i) (qm i) (hqm i)
    let U := (twistPeriods (src₁ σ).Λ (src₁ σ).quasi).adjugate
    ∃ hτ : U.det ≠ 0,
    let Ω := canonicalFrame U hτ
    U.det = twistTau ∧
    (    ∀ (β' : killedBy N B ≃+ ZMod N × ZMod N) (w : Col I (PairIndex I) → ZMod N),
      let w' := chosenBasisChange β β' (r ρ) w
      (∀ i, chosenGeneratorBase β' w' i = chosenGeneratorBase β w i) ∧
      (∀ j, ρ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
        Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) *
          (2 * Real.pi * Complex.I / (N:ℂ)))) ∧
      ∀ (x : MarkParam I (PairIndex I) → ℂ) (n : ℂ) (hn : n ≠ 0),
      twistTau • markedIncrementMatrix row col x n hn Ω U hτ =
        samplePeriodMatrix I (PairIndex I) U *
          (chosenTransportMatrix row col F).map (eval₂Hom ρ.toRingHom x)) ∧
    (∀ v : ℤ × ℤ, Ω (v.1,v.2) = ((src₁ σ).Λ v,(src₁ σ).quasi v)) ∧
    (∀ (i : I) (v : ℤ × ℤ),
      (src₁ σ).expV (((anchors σ i).Z,(anchors σ i).W) + Ω (v.1,v.2)) =
      (src₁ σ).expV ((anchors σ i).Z,(anchors σ i).W)) ∧
    Nonempty ((src₀ σ).Embed M₀ ρ.toRingHom (fun y => markedX (φ₀ y))) ∧
      ∃ emb : (src₁ σ).Embed M₁ ρ.toRingHom (fun y => markedX (φ₁ y)),
      ∃ lg : A₁ → ℂ,
      (∀ a, (src₁ σ).π (lg a) = emb.emb a) ∧
      Nonempty (MarkedArchSigmaData ρ.toRingHom (inc (g₂ true)) (fun b => markedX (φ₁ b))
        (fun b => markedY (φ₁ b)) (src₁ σ).S lg) ∧
      (∀ i k, emb.emb (a i k) = (src₁ σ).π ((anchors σ i).z k)) ∧
      (∀ i k, emb.emb (mark i k) = (src₁ σ).π ((anchors σ i).w k)) ∧
      (∀ i, emb.mapV (restrictPoints M₁.E.total (fieldPointArrow K F) (Rvec i)) =
        (src₁ σ).expV ((anchors σ i).Z,(anchors σ i).W)) := by
  intro family₁ A₀ A₁ φ₀ φ₁ inj₀ inj₁ compat₀ compat₁ a mark ha hm
  intro d idx U₀ R ok keep except hnum hkeep
  obtain ⟨r,hr⟩ := n6DoubleFromAnalytic data norm root β row col
  refine ⟨r, ?_, ?_⟩
  · intro ρ σ
    letI := σ.toAlgebra
    obtain ⟨hτ,hv,dt,hcols⟩ := hr ρ
    refine ⟨hτ,hv,dt,fun u => ⟨hnum u,?_⟩⟩
    intro β' y hy column
    exact ⟨hkeep u y hy,hcols β' column⟩
  intro ρ inc σ src₀ src₁ anchors U
  obtain ⟨hτ,hv,dt,hw⟩ := hr ρ
  refine ⟨hτ,dt,hw,hv,?_,chainNodeArchGridsFamilyAll M₀ M₁ g₂ g₃ deg₀ deg₁ family₀ family₁ Rvec qm hqm φ₀ φ₁ inj₀ inj₁ compat₀ compat₁ a mark ha hm ρ.toRingHom⟩
  intro i v
  have h : (canonicalFrame U hτ) (v.1,v.2) = ((src₁ σ).Λ v,(src₁ σ).quasi v) := hv v
  rw [map_add, h, (src₁ σ).periodV v, add_zero]
#print axioms n7ArchAll
end Q484.JointCrystal
