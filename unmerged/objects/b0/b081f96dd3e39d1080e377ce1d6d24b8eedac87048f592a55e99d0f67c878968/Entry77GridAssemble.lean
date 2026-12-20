import Q484.Katz.Entry77GridReadoutTwo
import Q484.Katz.Entry77GridSmall
import Q484.HeightFull.GridAffineValue
namespace Q484.Katz
open Q484.JointCrystal Q484.Height.ComplexFactor Q484.HeightFull Q484.Crystal Q484.CrystalFull
open Q484.HeightGrid Q484.Height Q484.Height.MarkedProjection Q484.Height.SigmaPeriods
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
variable {L M : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field M] [Algebra L M]
    [Algebra M ℂ] [DecidableEq M] {n d : ℕ} [NeZero n]
    {E₀ E₁ : WeierstrassCurve L}
local notation "G" => Multiplicative (Fin (d+1) → ZMod n)

def entry77GridAssembleValues {H : Type} (X : H → M) (B W W' : H → Entry77Axes → M)
    (x : H) : Values (F:=M) Entry77Labels :=
  ⟨X x,B x,W x,W' x,fun _ j => Empty.elim j,fun _ j => Empty.elim j⟩

variable (index : Fin d ≃ Letter Unit) (a₀ : Entry77GridReadout L M E₀)
    (a₁ : Entry77GridReadout L M E₁)
local notation "A" => periodForms (manyPairIndex index)
    (manyPairPeriod index a₀.frame (fun _ => a₁.frame)) (fun _ => false)
local notation "C" => entry77GridReadoutCharts a₀ a₁

theorem entry77GridAssemble (X : G → M) (B W W' : G → Entry77Axes → M)
    (hx : ∀ x, algebraMap M ℂ (X x) = (A).x (entry77GridArg x))
    (hb : ∀ x : G, x.toAdd ∉ entry77GridSmall index n → ∀ i,
      algebraMap M ℂ (B x i) = (A).t i (entry77GridArg x) - (C i).ζ ((A).z i (entry77GridArg x)))
    (hw : ∀ x : G, x.toAdd ∉ entry77GridSmall index n → ∀ i,
      algebraMap M ℂ (W x i) = (C i).X ((A).z i (entry77GridArg x)))
    (hw' : ∀ x : G, x.toAdd ∉ entry77GridSmall index n → ∀ i,
      algebraMap M ℂ (W' x i) = (C i).Y ((A).z i (entry77GridArg x)))
    (hs : ∀ x : G, x.toAdd ∉ entry77GridSmall index n → ∀ i,
      (C i).S ((A).z i (entry77GridArg x)) ≠ 0) :
    ∀ x : G, x.toAdd ∉ entry77GridSmall index n →
      GridManyValues (algebraMap M ℂ) (entry77GridAssembleValues X B W W' x) A C (entry77GridArg x) :=
  fun x h => ⟨hx x,hb x h,hw x h,hw' x h,fun _ j => Empty.elim j,
    fun _ j => Empty.elim j,hs x h,fun _ j => Empty.elim j,fun _ j => Empty.elim j⟩

theorem entry77GridAssemblePoints (X : G → M) (B : G → Entry77Axes → M)
    (E : Entry77Axes → WeierstrassCurve.Affine L)
    (P : G → ∀ i, ((E i).baseChange M).Point)
    (u : ∀ i, ℂ →+ (((E i).baseChange M).baseChange ℂ).Point)
    (aff : ∀ i t, (C i).S t ≠ 0 → ∃ he, u i t = .some ((C i).X t) ((C i).Y t / 2) he)
    (zeroes : ∀ i z, (C i).S z = 0 ↔ u i z = 0)
    (hx : ∀ x, algebraMap M ℂ (X x) = (A).x (entry77GridArg x))
    (hb : ∀ x : G, x.toAdd ∉ entry77GridSmall index n → ∀ i,
      algebraMap M ℂ (B x i) = (A).t i (entry77GridArg x) - (C i).ζ ((A).z i (entry77GridArg x)))
    (hu : ∀ x : G, x.toAdd ∉ entry77GridSmall index n → ∀ i,
      u i ((A).z i (entry77GridArg x)) = complexPointEmbedding (E i) M (P x i))
    (hp : ∀ x : G, x.toAdd ∉ entry77GridSmall index n → ∀ i, P x i ≠ 0) :
    ∀ x : G, x.toAdd ∉ entry77GridSmall index n →
      GridManyValues (algebraMap M ℂ) (entry77GridAssembleValues X B
        (fun y i => gridAffineX (E i) (P y i)) (fun y i => gridAffineY (E i) (P y i)) x)
        A C (entry77GridArg x) := by
  have eq (x : G) (h : x.toAdd ∉ entry77GridSmall index n) (i : Entry77Axes) :=
    gridAffineXY (E i) (u i) (aff i) (zeroes i) (P x i) _ (hu x h i) (hp x h i)
  exact entry77GridAssemble index a₀ a₁ X B _ _ hx hb (fun x h i => (eq x h i).2.1)
    (fun x h i => (eq x h i).2.2) (fun x h i => (eq x h i).1)
#print axioms entry77GridAssemble
#print axioms entry77GridAssemblePoints
end
end Q484.Katz
