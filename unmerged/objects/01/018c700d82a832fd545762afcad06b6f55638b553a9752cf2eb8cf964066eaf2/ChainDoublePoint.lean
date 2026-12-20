import Q484.SingleCrystal.ChainDoubleCoordinates
import Q484.JointCrystal.CurveBoxChartDecode
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine Q484.HeightGrid Q484.Height.SigmaPeriods
open Q484.Mixed Q484.Height.ComplexFactor Q484.FourierCut Q484.Crystal Q484.Upper
open scoped Classical
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] modeLabelsFintype
variable {I E A₀ A₁ F K : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [Field K] [Field F] [Algebra K F] [DecidableEq F] [Algebra F ℂ] {N : ℕ} [NeZero N]
    (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β : killedBy N A₁ ≃+ ZMod N × ZMod N)
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
local notation "G" => (Fin d → ZMod N)
local notation "Lab" => Labels (upperMarks (I := I))

local notation "Idx" => I ⊕ (Bool × Fin 2)
theorem chainDoublePoint
    (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ) (z t : I → ℂ) (γ : PairIndex I → ℂ)
    (Λ η : Idx → ℤ × ℤ →+ ℂ)
    (blocks : ∀ i, manyNodeSplitOmega Ω₀ Ω i = twistPeriods (Λ i) (η i))
    (W₀ W₁ : WeierstrassCurve.Affine K)
    (π : I → E →+ A₁)
    (proj : ∀ (v : killedBy N E) (i : I), π i v.val = (β.symm ((basis v).1 i)).val)
    (φ₀ : A₀ →+ Point (W₀.baseChange F)) (φ₁ : A₁ →+ Point (W₁.baseChange F))
    (u : ∀ i, ℂ →+ Point (((doubleGridCurve W₀ W₁ i).baseChange F).baseChange ℂ))
    (hq : ∀ i, complexPointEmbedding W₁ F (φ₁ (π i Q)) = u (.inl i) (z i / N))
    (hm : ∀ i (v : ℤ × ℤ), complexPointEmbedding W₁ F (φ₁ (β.symm (v.1,v.2)).val) =
      u (.inl i) (Λ (.inl i) v / N))
    (h₀ : ∀ j (v : ℤ × ℤ), complexPointEmbedding W₀ F (φ₀ (β₀.symm (v.1,v.2)).val) =
      u (.inr (false,j)) (Λ (.inr (false,j)) v / N))
    (h₁ : ∀ j (v : ℤ × ℤ), complexPointEmbedding W₁ F (φ₁ (β.symm (v.1,v.2)).val) =
      u (.inr (true,j)) (Λ (.inr (true,j)) v / N))
    (x : G) :
    let f := idx.symm
    let A := periodForms ((modeColumns I).trans f)
      (manyNodeSplitPeriods f Ω₀ Ω (twistLiftColumns z t) γ) (columnFlip ∘ idx)
    let p := fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N x) j : ℂ)
    let y := curveModelDecode N P₀ Q hQ basis β₀ β (x ∘ f)
    ∀ i, u i (A.z i p) = complexPointEmbedding (doubleGridCurve W₀ W₁ i) F
      (doubleGridQ W₀ W₁ (fun a j => π j a) φ₀ φ₁ (curveModelMarked N P₀ y.1)
        (fun j => (y.2.1 j).val) (fun j => (y.2.2 j).val) i) := by
  intro f A p y i
  let c := columnSplit I N (x ∘ f)
  let v := gridPeriodLift f x
  have he : A.z i p = ((gridPeriodCount I c.1.1.val i : ℂ) * Sum.elim z (fun _ => 0) i + Λ i (v i)) / N := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne N)),mul_comm]
    exact ((chainDoublePeriodLog f Ω₀ Ω γ Λ η blocks z t x).2 (fun _ => 0) (fun _ => 0)).1 i
  rw [he]
  have lift := gridPeriodLift_mod f x i
  rcases i with i | ⟨_|_,j⟩
  · change _ = complexPointEmbedding W₁ F (φ₁ (π i (curveModelMarked N P₀ y.1)))
    unfold y f
    rw [curveBoxDecode_marked P₀ Q hQ idx basis β₀ β π proj]
    change _ = complexPointEmbedding W₁ F (φ₁ (c.1.1.val • π i Q + (β.symm (c.1.2.1 i)).val))
    change (((v (.inl i)).1 : ZMod N), ((v (.inl i)).2 : ZMod N)) = c.1.2.1 i at lift
    rw [← lift,map_add,map_nsmul,map_add,map_nsmul,hq i,hm i]
    simp only [gridPeriodCount,Sum.elim_inl,add_div,mul_div_assoc,map_add]
    rw [← nsmul_eq_mul,map_nsmul]
  · change _ = complexPointEmbedding W₀ F (φ₀ (β₀.symm (c.2.1 0 j,c.2.1 1 j)).val)
    change (((v (.inr (false,j))).1 : ZMod N), ((v (.inr (false,j))).2 : ZMod N)) = (c.2.1 0 j,c.2.1 1 j) at lift
    rw [← lift,h₀ j]
    simp [gridPeriodCount]
  · change _ = complexPointEmbedding W₁ F (φ₁ (β.symm (c.2.2 0 j,c.2.2 1 j)).val)
    change (((v (.inr (true,j))).1 : ZMod N), ((v (.inr (true,j))).2 : ZMod N)) = (c.2.2 0 j,c.2.2 1 j) at lift
    rw [← lift,h₁ j]
    simp [gridPeriodCount]
#print axioms chainDoublePoint
end
end Q484.JointCrystal
