import Q484.HeightFull.ChosenJinBadFinite
import Q484.HeightFull.ChosenJinScaleGeometry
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
open Q484.MovingCompare Q484.AddChange
local notation "P₁" => (manyNodeSplitPeriods f Ω₀ Ω₁ βbase γ₀)
open Q484.Local Q484.AddChange NumberField Finset
open scoped NumberField
theorem chosenJinNodeSample {K P : Type} [Field K] [NumberField K]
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
      Fintype.card (Fin d → ZMod N)) * (Fintype.card P).choose c) < q^c)
    {U : Type} (p : ℕ) (hpos : 0 < p) (y : (Fin d → ZMod N) → U → K)
    (eq : ∀ i w, y i w = 0 ∨ ∃ j, y i w = (p:K)^3 * coord i j) :
    let maxCost := Csample * (1 + Real.log N + ((⌈x^31⌉₊^2 : ℕ).choose 2 : ℝ))
    let cap := maxCost + 3 * Real.log p
    ∃ (sample : Finset (Fin d → ZMod N)) (bad : FinitePlace K → Finset (Fin d → ZMod N))
      (bad' : InfinitePlace K → Finset (Fin d → ZMod N)) (b : FinitePlace K → ℝ),
      sample.Nonempty ∧ sample.card = ⌈x^31⌉₊^2 ∧
      (∀ l i, (sample.filter fun z => i+z ∈ bad l).card ≤ c) ∧
      (∀ l i, (sample.filter fun z => i+z ∈ bad' l).card ≤ c) ∧
      (∀ v, 0 ≤ b v) ∧ (∀ s₀, coefficientCost s₀ b (fun _ => 0) ≤ maxCost + Real.log N) ∧
      (∀ v i, i ∉ bad v → ∀ j, v (y i j) ≤ Real.exp (b v)) ∧
      (∀ v i, i ∉ bad' v → ∀ j, ‖v.embedding (y i j)‖ ≤ Real.exp cap) ∧
      (∀ i, jointEnvelope (fun z => ∃ j, y i j = z) cap) := by
  intro maxCost cap
  obtain ⟨A,B,H,_,ha,hb,_,hh,⟨geo⟩⟩ := chosenJinBadFinite f bounds fw hsz hq hc hcg haway hi hp ht
  let scaled := chosenJinScaleGeometry geo p hpos y eq
  obtain ⟨sample,bad,bad',b,hs,hcard,hf,har,hb₀,cost,reg,arch⟩ := chosenJinSample scaled
  refine ⟨sample,bad,bad',b,hs,hcard,hf,har,hb₀,fun s => (cost s).trans hb,reg,?_,?_⟩
  · exact fun v i ok j => (arch v i ok j).trans (Real.exp_le_exp.mpr (add_le_add_left ha _))
  · intro i
    exact (scaled.row i).mono (fun _ hz => hz) (add_le_add_left hh _)
#print axioms chosenJinNodeSample
end Q484.Height
