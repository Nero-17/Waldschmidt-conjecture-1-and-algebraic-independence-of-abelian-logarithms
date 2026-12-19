import Q484.SingleCrystal.ChainDoubleRowsBase
import Q484.SingleCrystal.ChainDoubleCoordinates
import Q484.HeightFull.GridVectorDivision
import Q484.HeightFull.GridPeriodLog
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine
open Q484.Height.ComplexFactor Q484.Crystal Q484.Mixed Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {I E A₀ A₁ F K : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [Field K] [Field F] [Algebra K F] [DecidableEq F] [Algebra F ℂ] {N : ℕ} [NeZero N]
    {d : ℕ}
local notation "Lab" => Labels (upperMarks (I := I))
local notation "Idx" => (I ⊕ (Bool × Fin 2))
variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
theorem chainDoubleRowsSecond
    (f : Col I (PairIndex I) ≃ Fin d) (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (γ : PairIndex I → ℂ) (Λ η : Idx → ℤ × ℤ →+ ℂ)
    (blocks : ∀ i : Idx, manyNodeSplitOmega Ω₀ Ω i = twistPeriods (Λ i) (η i))
    (z₀ t₀ : I → ℂ) (x : Fin d → ZMod N)
    (W₀ W₁ : WeierstrassCurve.Affine K)
    (base : E → I → A₁) (mark : ∀ i, upperMarks i → A₁)
    (φ₀ : A₀ → Point (W₀.baseChange F)) (φ₁ : A₁ → Point (W₁.baseChange F))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → Idx → F)
    (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁)
    (h₀ : ∀ x, x ≠ 0 → φ₀ x ≠ 0) (h₁ : ∀ x, x ≠ 0 → φ₁ x ≠ 0)
    (good : manyNodeDoubleGood base mark (x (f .scalar)) z a b)
    (charts : Idx → EllipticChart Lab) 
    (u : ∀ i, ℂ →+ Point (((doubleGridCurve W₀ W₁ i).baseChange F).baseChange ℂ))
    {T : Idx → Type*} [∀ i, AddCommGroup (T i)]
    (expV : ∀ i, (ℂ × ℂ) →+ T i)
    (sectionV : ∀ i, Point (((doubleGridCurve W₀ W₁ i).baseChange F).baseChange ℂ) → T i)
    (inc : ∀ i, ℂ →+ T i)
    (vertical : ∀ i c, expV i (0,c) = 0 → c = 0)
    (chart : ∀ i x y, u i x ≠ 0 → expV i (x,y + (charts i).ζ x) = sectionV i (u i x) + inc i y)
    (period : ∀ i v, expV i (Λ i v,η i v) = 0)
    :
    let A := periodForms ((modeColumns I).trans f)
      (manyNodeSplitPeriods f Ω₀ Ω (twistLiftColumns z₀ t₀) γ) (columnFlip ∘ f.symm)
    let p := fun j => (Q484.FourierCut.gridPoint (residuePoint x) j : ℂ)
    let β := twistLiftColumns z₀ t₀
    let r := x (f .scalar)
    (∀ i, u i (A.z i p) = complexPointEmbedding (doubleGridCurve W₀ W₁ i) F
       (doubleGridQ W₀ W₁ base φ₀ φ₁ z a b i)) →
    (∀ i, N • (sectionV i (complexPointEmbedding (doubleGridCurve W₀ W₁ i) F
      (doubleGridQ W₀ W₁ base φ₀ φ₁ z a b i)) + inc i (algebraMap F ℂ (vec r z a b i))) =
      gridPeriodCount I r.val i • expV i (pureExtend β i 0,pureExtend β i 1)) →
    ∀ i, algebraMap F ℂ (vec r z a b i) = A.t i p - (charts i).ζ (A.z i p) := by
  intro A p β r point division
  have h := (chainDoublePeriodLog f Ω₀ Ω γ Λ η blocks z₀ t₀ x).2 (fun _ => 0) (fun _ => 0)
  refine chainDoubleRowsBase W₀ W₁ base mark φ₀ φ₁ vec r z a b h₀ h₁ good charts A p u point
    expV sectionV inc vertical chart Λ η period (gridPeriodLift f x) β ?_ ?_ division
  · intro i
    cases i <;> exact h.1 _
  · intro i
    cases i <;> exact h.2 _
#print axioms chainDoubleRowsSecond
end Q484.JointCrystal
