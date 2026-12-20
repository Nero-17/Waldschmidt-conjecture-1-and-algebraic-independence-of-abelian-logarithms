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
def ChainNodeBounds {K : Type} [Field K] [NumberField K] {N : ℕ} [NeZero N]
    (q awayCount : ℕ) (x Csample : ℝ) (recv : Finset (FinitePlace K))
    (coord : (Fin d → ZMod N) → Unit × MarkedProjection.P Lab → K) : Prop :=
    ∃ (Acoord B₀ B₁ H : ℝ)
    (accept : ↥recv → (Fin d → ZMod N) → Prop) (arch : InfinitePlace K → (Fin d → ZMod N) → Prop)
    (bad : FinitePlace K → (CurveBoxBlock I) → ZMod N → Finset (Fin 2 → ZMod N))
    (b₀ b₁ : FinitePlace K → ℝ),
    (∀ v y, (univ.filter fun a => ¬ accept v (y + curveSampleEmbed (N:=N) f.symm a)).card * q ≤ Fintype.card ((CurveBoxBlock I) → (Fin 2 → ZMod N)) ) ∧
    (∀ v y, (univ.filter fun a => ¬ arch v (y + curveSampleEmbed (N:=N) f.symm a)).card * q ≤ Fintype.card ((CurveBoxBlock I) → (Fin 2 → ZMod N)) ) ∧
    (∀ y, jointEnvelope (fun z => ∃ i, coord y i = z) H ) ∧
    (∀ v y, arch v y → ∀ i, ‖v.embedding (coord y i)‖ ≤ Real.exp Acoord ) ∧
    (∀ v ∉ recv, ∀ r, ∑ b, (bad v b r).card ≤ awayCount ) ∧
    (∀ st, coefficientCost st b₀ (fun _ => 0) ≤ B₀ ) ∧
    (∀ st, coefficientCost st b₁ (fun _ => 0) ≤ B₁ ) ∧
    (∀ (v : ↥recv) y, accept v y → ∀ i, v.val (coord y i) ≤ Real.exp (b₀ v.val) ) ∧
    (∀ v ∉ recv, ∀ y, curveBoxChartKeep f.symm (bad v) y → ∀ i, v (coord y i) ≤ Real.exp (b₁ v) ) ∧
    (∀ v, 0 ≤ b₀ v) ∧ (∀ v, 0 ≤ b₁ v) ∧
    let maxCost := Csample * (1 + Real.log N + ((⌈x^31⌉₊^2 : ℕ).choose 2 : ℝ))
    0 ≤ Acoord ∧ Acoord ≤ maxCost ∧ B₀+B₁ ≤ maxCost + Real.log N ∧ 0 ≤ H ∧ H ≤ maxCost
end Q484.Height
