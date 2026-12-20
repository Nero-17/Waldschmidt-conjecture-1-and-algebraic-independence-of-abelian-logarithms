import Q484.SingleCrystal.ChainNodeArchGridsAnchor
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

theorem chainNodeArchGridsFamilyAll {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (M₀ M₁ : ManyNodeVectorModel K) (g₂ g₃ : Bool → K)
    (deg₀ : M₀.E.degree = 1) (deg₁ : M₁.E.degree = 1)
    (family₀ : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M₀.E M₀.e M₀.s M₀.c (g₂ false))
    (family₁ : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M₁.E M₁.e M₁.s M₁.c (g₂ true))
    (Rvec : I → M₁.E.points) (qm : ∀ i, WindowLabels i → M₁.A.points)
    (hqm : ∀ i k, qm i k ≠ 0) :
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
    (_hm : ∀ i k, mark i k = restrictPoints M₁.A.variety (fieldPointArrow K F) (qm i k))
    (embeddingN7 : F →+* ℂ),
    let inc := algebraMap K F
    let σ := (embeddingN7.comp inc).toRatAlgHom
    let src₀ := fun σ : K →ₐ[ℚ] ℂ => letI := σ.toRingHom.toAlgebra; M₀.archSource (family₀ σ)
    let src₁ := fun σ : K →ₐ[ℚ] ℂ => letI := σ.toRingHom.toAlgebra; M₁.archSource (family₁ σ)
    let anchors := fun (σ : K →ₐ[ℚ] ℂ) (i : I) => letI := σ.toRingHom.toAlgebra; M₁.archAnchor (family₁ σ) (Rvec i) (qm i) (hqm i)
    Nonempty ((src₀ σ).Embed M₀ embeddingN7 (fun y => markedX (φ₀ y))) ∧
      ∃ emb : (src₁ σ).Embed M₁ embeddingN7 (fun y => markedX (φ₁ y)),
      ∃ lg : A₁ → ℂ,
      (∀ a, (src₁ σ).π (lg a) = emb.emb a) ∧
      Nonempty (MarkedArchSigmaData embeddingN7 (inc (g₂ true)) (fun b => markedX (φ₁ b))
        (fun b => markedY (φ₁ b)) (src₁ σ).S lg) ∧
      (∀ i k, emb.emb (a i k) = (src₁ σ).π ((anchors σ i).z k)) ∧
      (∀ i k, emb.emb (mark i k) = (src₁ σ).π ((anchors σ i).w k)) ∧
      (∀ i, emb.mapV (restrictPoints M₁.E.total (fieldPointArrow K F) (Rvec i)) =
        (src₁ σ).expV ((anchors σ i).Z,(anchors σ i).W)) := by
  intro A₀ A₁ φ₀ φ₁ inj₀ inj₁ compat₀ compat₁ a mark ha hm embeddingN7 inc σ src₀ src₁ anchors
  letI : Algebra K ℂ := σ.toRingHom.toAlgebra
  let τ : F →ₐ[K] ℂ := { embeddingN7 with commutes' := fun _ => rfl }
  obtain ⟨lg,law,target⟩ := markedArchSigmaTarget M₁.E M₁.e M₁.s M₁.c (g₂ true) (g₃ true)
    (family₁ σ) φ₁ inj₁ compat₁ τ
  have hs (i : I) := M₁.archAnchor_spec (family₁ σ) (Rvec i) (qm i) (hqm i) (g₃ true) φ₁ inj₁ compat₁ deg₁ τ
  refine ⟨⟨M₀.archEmbed (family₀ σ) (g₃ false) φ₀ inj₀ compat₀ deg₀ τ⟩,
    M₁.archEmbed (family₁ σ) (g₃ true) φ₁ inj₁ compat₁ deg₁ τ,lg,law,target,?_,?_,fun i => (hs i).2.2⟩
  · intro i k
    rw [ha]
    exact (hs i).1 k
  · intro i k
    rw [hm]
    exact (hs i).2.1 k
#print axioms chainNodeArchGridsFamilyAll
end Q484.JointCrystal

