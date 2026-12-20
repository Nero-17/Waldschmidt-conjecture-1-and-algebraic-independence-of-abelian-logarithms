import Q484.SignedFull.DirectPsiWindowPrices
noncomputable section
namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 11000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
open Q484.Scales MarkedProjection ComplexFactor


open Q484.PositiveSection Q484.Crystal Q484.JointCrystal
open Q484.Upper Q484.Stopping Q484.Corners Q484.Compression Q484.Criterion Q484.Tensor WeierstrassCurve.Affine
attribute [local instance] modeLabelsFintype
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 40000
variable {I L : Type} [Fintype I] [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] [Field L] [NumberField L] {d : ℕ}

    (f : Col I (PairIndex I) ≃ Fin d)
    (E₀ : I ⊕ (Bool × Fin 2) → EllipticChart (Labels (upperMarks (I := I))))
    (Ω₀ Ω₁ : Matrix (Fin 2) (Fin 2) ℂ) (βbase : I → Fin 2 → ℂ) (γ₀ : PairIndex I → ℂ)
set_option quotPrecheck false
local notation "Lab" => Labels (upperMarks (I := I))
local notation "e" => ((modeColumns I).trans f)
local notation "s" => (columnFlip ∘ f.symm)
local notation "M₁" => (manyNodeSplitBasis f Ω₀ Ω₁ βbase γ₀ (manyNodeFrameCross (fun i j => (E₀ i).ζ ((E₀ i).q i j)) (fun i j => (E₀ i).q i j)))
open Q484.MovingCompare
local notation "P₁" => (manyNodeSplitPeriods f Ω₀ Ω₁ βbase γ₀)
open Q484.Local Q484.AddChange NumberField Finset
open scoped NumberField
def ChainNodeWindowReal
    (periods : I ⊕ (Bool × Fin 2) → FW.Periods)
    (g₂ : I ⊕ (Bool × Fin 2) → L) (Y : ∀ i, Lab i → L) (imag : L)
    {K : Type} [Field K] [Algebra L K] [NumberField K] [DecidableEq K] {N : ℕ} [NeZero N]
    {E A₀ A₁ : Type} [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [DistribMulAction (K ≃ₐ[L] K) E] [DistribMulAction (K ≃ₐ[L] K) A₀] [DistribMulAction (K ≃ₐ[L] K) A₁]
    (P₂ Q : E) (hQ : N • Q = P₂)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (W₀ W₁ : WeierstrassCurve.Affine L) (τ₀ : K →ₐ[ℚ] ℂ)
    (q awayCount : ℕ) (x Csample : ℝ) (recv : Finset (FinitePlace K)) (p : ℕ)
    (base : E → I → A₁) (mark : ∀ i : I, upperMarks i → A₁)
    (φ₀ : A₀ → Point (W₀.baseChange K)) (φ₁ : A₁ → Point (W₁.baseChange K))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → (I ⊕ (Bool × Fin 2)) → K)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Lab i → K) : Prop :=
    ChainDoubleInput P₂ Q hQ basis β₀ β₁ f.symm Ω₀ Ω₁ βbase γ₀ E₀ periods imag g₂ Y W₀ W₁ base mark φ₀ φ₁ vec tor τ₀ ∧
    let ok := manyNodeDoubleGood (N := N) (A₀ := A₀) base mark
    let data := manyNodeDoublePhysical (K:=L) (F:=K) W₀ W₁ base mark φ₀ φ₁ vec tor
    let keep := manyNodeDoubleRows P₂ Q hQ basis β₀ β₁ f.symm ok
    let values := manyNodeDoubleRows P₂ Q hQ basis β₀ β₁ f.symm data
    let pt := fun y => MarkedProjection.point (keep y) (values y)
    let coord := fun y (j : Unit × MarkedProjection.P Lab) => pt y j.1 j.2 / pt y j.1 (MarkedProjection.denom Lab j.1)
    ∃ Cr : ℝ, ChainNodeCostBounds f p Cr q awayCount x Csample recv coord
theorem ChainNodeWindowReal.forget
    (periods : I ⊕ (Bool × Fin 2) → FW.Periods)
    (g₂ : I ⊕ (Bool × Fin 2) → L) (Y : ∀ i, Lab i → L) (imag : L)
    {K : Type} [Field K] [Algebra L K] [NumberField K] [DecidableEq K] {N : ℕ} [NeZero N]
    {E A₀ A₁ : Type} [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [DistribMulAction (K ≃ₐ[L] K) E] [DistribMulAction (K ≃ₐ[L] K) A₀] [DistribMulAction (K ≃ₐ[L] K) A₁]
    (P₂ Q : E) (hQ : N • Q = P₂)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (W₀ W₁ : WeierstrassCurve.Affine L) (τ₀ : K →ₐ[ℚ] ℂ)
    (q awayCount : ℕ) (x Csample : ℝ) (recv : Finset (FinitePlace K)) (p : ℕ)
    (base : E → I → A₁) (mark : ∀ i : I, upperMarks i → A₁)
    (φ₀ : A₀ → Point (W₀.baseChange K)) (φ₁ : A₁ → Point (W₁.baseChange K))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → (I ⊕ (Bool × Fin 2)) → K)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Lab i → K)
    (h : ChainNodeWindowReal f E₀ Ω₀ Ω₁ βbase γ₀ periods g₂ Y imag P₂ Q hQ basis β₀ β₁
      W₀ W₁ τ₀ q awayCount x Csample recv p base mark φ₀ φ₁ vec tor) :
    ChainNodeReal f E₀ Ω₀ Ω₁ βbase γ₀ periods g₂ Y imag P₂ Q hQ basis β₀ β₁ W₀ W₁ τ₀ q awayCount x Csample recv := by
  obtain ⟨input,Cr,bounds⟩ := h
  exact ⟨base,mark,φ₀,φ₁,vec,tor,input,ChainNodeCostBounds.forget f bounds⟩
#print axioms ChainNodeWindowReal.forget
end Q484.Height
end

