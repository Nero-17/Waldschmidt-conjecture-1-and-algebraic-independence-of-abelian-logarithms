import Q484.HeightFull.GridPeriodLog
import Q484.SingleCrystal.ChainManySplitPeriods
import Q484.SingleCrystal.ChainDoubleRows
namespace Q484.JointCrystal
open Q484.Mixed Q484.Height.MarkedProjection Matrix Q484.Height Q484.Crystal Q484.Height.ComplexFactor Q484.FourierCut
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option quotPrecheck false
variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d : ℕ}
    (f : Col I (PairIndex I) ≃ Fin d) (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (b : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ)

local notation "e" => ((modeColumns I).trans f)
local notation "P" => (manyNodeSplitPeriods f Ω₀ Ω b γ)
local notation "D" => (manyNodeSplitOmega (I := I) Ω₀ Ω)

private def nodeRow (k : Fin d) := match f.symm k with
  | .fixed _ _ => Ω₀
  | _ => Ω

private theorem nodeEntry (k j : Fin d) :
    P k j = analyticMatrix e (nodeRow f Ω₀ Ω k) (pureExtend b) (centerExtend γ) k j := by
  simp only [manyNodeSplitPeriods, Matrix.of_apply,nodeRow]
  cases f.symm k <;> rfl

private theorem nodeLog (i : I ⊕ (Bool × Fin 2)) (r : Fin 2) :
    nodeRow f Ω₀ Ω (logIndex e i r) = D i := by
  rcases i with i | ⟨a,j⟩
  · simp [nodeRow,logIndex,modeColumns,manyNodeSplitOmega]
  · cases a <;> simp [nodeRow,logIndex,modeColumns,manyNodeSplitOmega]

local notation "s" => (columnFlip ∘ f.symm)
variable {N : ℕ} [NeZero N] (x : Fin d → ZMod N)
local notation "g" => (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N x) j : ℂ))
local notation "A" => (periodForms e P s)

theorem chainDoubleScalar :
    (A).x g = ((x (f .scalar)).val:ℂ)/N := by
  change (P *ᵥ flipLabel s g) (e none) = _
  simp only [Matrix.mulVec,dotProduct,nodeEntry]
  change (analyticMatrix e (nodeRow f Ω₀ Ω (e none)) (pureExtend b) (centerExtend γ) *ᵥ flipLabel s g) (e none) = _
  rw [analytic_apply]
  change flipLabel s g (f .scalar) = _
  have hs : s (f .scalar) = false := by simp [columnFlip]
  simp only [flipLabel,hs,Bool.false_eq_true,ite_false]
  change (((((x (f .scalar)).val : ℝ) / (N:ℝ)) : ℝ) : ℂ) = _
  rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]

theorem chainDoubleRow (i : I ⊕ (Bool × Fin 2)) (r : Fin 2) (y : Fin d → ℂ) :
    (P *ᵥ y) (logIndex e i r) = (fullPeriods f (D i) b γ *ᵥ y) (logIndex e i r) := by
  simp only [Matrix.mulVec,dotProduct,nodeEntry,nodeLog]
  rfl

theorem chainDoublePeriodLog
    (Λ quasi : I ⊕ (Bool × Fin 2) → ℤ × ℤ →+ ℂ)
    (blocks : ∀ i, D i = twistPeriods (Λ i) (quasi i)) (z t : I → ℂ)
    (y : Fin d → ZMod N) :
    let Z := periodForms e (manyNodeSplitPeriods f Ω₀ Ω (twistLiftColumns z t) γ) s
    let p := fun j => (Q484.FourierCut.gridPoint (residuePoint y) j : ℂ)
    let k := gridPeriodCount I (columnSplit I N (y ∘ f)).1.1.val
    Z.x p = ((columnSplit I N (y ∘ f)).1.1.val : ℂ)/N ∧
    ∀ z' t' : Bool × Fin 2 → ℂ,
      (∀ i, (N:ℂ)*Z.z i p = k i * Sum.elim z z' i + Λ i (gridPeriodLift f y i)) ∧
      (∀ i, (N:ℂ)*Z.t i p = k i * Sum.elim t t' i + quasi i (gridPeriodLift f y i)) := by
  intro Z p k
  refine ⟨chainDoubleScalar f Ω₀ Ω (twistLiftColumns z t) γ y,?_⟩
  intro z' t'
  have hh i r := chainDoubleRow f Ω₀ Ω (twistLiftColumns z t) γ i r (flipLabel s p)
  constructor
  · intro i
    change (N:ℂ) * (manyNodeSplitPeriods f Ω₀ Ω (twistLiftColumns z t) γ *ᵥ flipLabel s p) (logIndex e i 0) = _
    rw [hh,blocks]
    exact ((gridPeriodLog f (Λ i) (quasi i) z t γ y).2 z' t').1 i
  · intro i
    change (N:ℂ) * (manyNodeSplitPeriods f Ω₀ Ω (twistLiftColumns z t) γ *ᵥ flipLabel s p) (logIndex e i 1) = _
    rw [hh,blocks]
    exact ((gridPeriodLog f (Λ i) (quasi i) z t γ y).2 z' t').2 i

#print axioms chainDoublePeriodLog
end
end Q484.JointCrystal
