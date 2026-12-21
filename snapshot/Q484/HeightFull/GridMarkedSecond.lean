import Q484.HeightFull.GridVectorDivision
import Q484.HeightFull.GridPeriodLog

namespace Q484.Height.MarkedProjection
open WeierstrassCurve.Affine Q484.Crystal Q484.Mixed ComplexFactor Q484.FourierCut
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    (W : WeierstrassCurve.Affine K)
    {I : Type} [LinearOrder I] {n N : ℕ} [NeZero N]
local notation "Pt" => Point (W.baseChange L)
local notation "Idx" => (I ⊕ (Bool × Fin 2))
local notation "Lab" => Labels (upperMarks (I := I))

theorem gridMarkedSecond (E : EllipticChart Lab)
    (f : Col I (PairIndex I) ≃ Fin n) (z t : I → ℂ) (γ : PairIndex I → ℂ)
    (Λ quasi : ℤ × ℤ →+ ℂ) (y : Fin n → ZMod N)
    (Q : Idx → Pt) (P : ∀ i, Lab i → Pt) (c : ∀ i, Lab i → L) (B : Idx → L)
    {T H : Type} [AddCommGroup T] [AddCommGroup H]
    (expV : (ℂ × ℂ) →+ T) (u : ℂ →+ H) (s : H → T) (inc : ℂ →+ T)
    (vertical : ∀ a, expV (0,a) = 0 → a = 0)
    (period : ∀ v, expV (Λ v,quasi v) = 0)
    (chart : ∀ a b, u a ≠ 0 → expV (a,b + E.ζ a) = s (u a) + inc b)
    (zeroes : ∀ a, E.S a = 0 ↔ u a = 0) :
    let A := periodForms ((modeColumns I).trans f)
      (fullPeriods f (twistPeriods Λ quasi) (twistLiftColumns z t) γ) (columnFlip ∘ f.symm)
    let p := fun j => (gridPoint (residuePoint y) j : ℂ)
    let m := (columnSplit I N (y ∘ f)).1.1.val
    (∃ b, GridValues (algebraMap L ℂ) (gridPhysical W m N Q P b c) A E p) →
    (∀ i, N • (s (u (A.z i p)) + inc (algebraMap L ℂ (B i))) =
      gridPeriodCount I m i • expV (Sum.elim z (fun _ => 0) i,Sum.elim t (fun _ => 0) i)) →
    GridValues (algebraMap L ℂ) (gridPhysical W m N Q P B c) A E p := by
  intro A p m grid division
  obtain ⟨b,hb⟩ := grid
  have he : b = B := by
    apply gridPhysicalSecond W E A p m N Q P b B c hb
    intro i
    have h := (gridPeriodLog f Λ quasi z t γ y).2 (fun _ => 0) (fun _ => 0)
    exact gridVectorDivision expV vertical (period (gridPeriodLift f y i)) (h.1 i) (h.2 i)
      _ (division i) (B i) E.ζ (chart _ _ (mt (zeroes _).mpr (hb.regular i)))
  rw [← he]
  exact hb
#print axioms gridMarkedSecond
end
end Q484.Height.MarkedProjection
