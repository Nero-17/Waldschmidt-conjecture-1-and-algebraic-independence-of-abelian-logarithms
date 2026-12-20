import Q484.SingleCrystal.ChainManySplitPeriods
import Q484.SingleCrystal.ChainDoubleRows
namespace Q484.JointCrystal
open Matrix Q484.Height Q484.Crystal Q484.Height.ComplexFactor Q484.FourierCut
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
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
  simp [flipLabel,columnFlip,Q484.FourierCut.gridPoint,torsionEquiv]

theorem chainDoubleLog (i : I ⊕ (Bool × Fin 2)) (r : Fin 2) :
    (N:ℂ) * ((P *ᵥ flipLabel s g) (logIndex e i r)) =
      pureExtend b i r * ((x (f .scalar)).val:ℂ) +
      (D i *ᵥ fun t => if s (logIndex e i t) then -((x (logIndex e i t)).val:ℂ)
        else ((x (logIndex e i t)).val:ℂ)) r := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have he (j : Fin d) : (N:ℂ) * flipLabel s g j =
      if s j then -((x j).val:ℂ) else ((x j).val:ℂ) := by
    simp only [flipLabel,Q484.FourierCut.gridPoint,Complex.ofReal_div,Complex.ofReal_natCast]
    change (N:ℂ) * (if s j then -(((x j).val:ℂ) / N) else ((x j).val:ℂ) / N) = _
    split <;> field_simp
  have hr : (P *ᵥ flipLabel s g) (logIndex e i r) =
      (analyticMatrix e (D i) (pureExtend b) (centerExtend γ) *ᵥ flipLabel s g) (logIndex e i r) := by
    simp only [Matrix.mulVec,dotProduct,nodeEntry,nodeLog]
  rw [hr,analytic_log,mul_add,mul_left_comm,he]
  have hs : s (e none) = false := by change columnFlip (f.symm (f .scalar)) = false; simp [columnFlip]
  simp only [hs,Bool.false_eq_true,if_false]
  congr 1
  change (N:ℂ) * (D i *ᵥ fun t => flipLabel s g (logIndex e i t)) r = _
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm,he]
#print axioms chainDoubleScalar
#print axioms chainDoubleLog
end
end Q484.JointCrystal
