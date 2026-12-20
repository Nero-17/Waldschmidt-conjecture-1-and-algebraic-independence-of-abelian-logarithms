import Q484.SingleCrystal.ChainNodeBounds
import Q484.JointCrystal.ManyNodeSampleCombined
import Q484.SingleCrystal.ChainWindowUniform
import Q484.Upper.Tower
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
theorem chosenJinBadFinite {K P : Type} [Field K] [NumberField K]
    [Fintype P] [DecidableEq P] [Nonempty P] {N : ℕ} [NeZero N]
    {q awayCount c : ℕ} {x Csample : ℝ} {recv : Finset (FinitePlace K)}
    {coord : (Fin d → ZMod N) → Unit × MarkedProjection.P Lab → K}
    (bounds : ChainNodeBounds f q awayCount x Csample recv coord)
    (fw : complexBallApproximation K)
    (hsz : Fintype.card P = ⌈x^31⌉₊^2) (hq : 0 < q)
    (hc : c ≤ Fintype.card P) (hcg : Fintype.card (CurveBoxBlock I) ≤ c)
    (haway : awayCount ≤ c)
    (hi : 3 * ((Fintype.card P).choose 2 * Fintype.card (CurveBoxBlock I)) < N^2)
    (hp : 3 * (Fintype.card P * Fintype.card P) <
      Fintype.card (CurveBoxBlock I → Fin 2 → ZMod N))
    (ht : 3 * (((recv.card + Fintype.card (InfinitePlace K)) *
      Fintype.card (Fin d → ZMod N)) * (Fintype.card P).choose c) < q^c) :
    let maxCost := Csample * (1 + Real.log N + ((⌈x^31⌉₊^2 : ℕ).choose 2 : ℝ))
    ∃ A B H : ℝ, 0 ≤ A ∧ A ≤ maxCost ∧ B ≤ maxCost + Real.log N ∧
      0 ≤ H ∧ H ≤ maxCost ∧ Nonempty (ChainShiftJetGeometry c x A B H coord) := by
  obtain ⟨A,B₀,B₁,H,accept,arch,bad,b₀,b₁,ha,hw,row,archBound,cut,cost₀,cost₁,
    receive,away,hb₀,hb₁,hA,hA₁,hB,hH,hH₁⟩ := bounds
  exact ⟨A,B₀+B₁,H,hA,hA₁,hB,hH,hH₁,⟨manyNodeSampleCombined f.symm coord fw hsz recv hq hc hcg
    hi hp ht accept arch ha hw row archBound bad (fun v hv r => (cut v hv r).trans haway)
    b₀ b₁ hb₀ hb₁ cost₀ cost₁ receive away⟩⟩
#print axioms chosenJinBadFinite
end Q484.Height
