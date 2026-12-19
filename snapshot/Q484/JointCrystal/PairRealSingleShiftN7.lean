import Q484.SingleCrystal.ChainShiftInput
import Q484.JointCrystal.PairRealSingleMassN7

namespace Q484.JointCrystal
open Q484.MovingCompare Q484.Local Q484.Height Q484.HeightFull Q484.Arch
open Q484.Smooth Q484.CompareFull Q484.Height.MarkedProjection MvPolynomial
open Q484.QuantTheta Q484.Mixed Q484.Main Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.PositiveSection Q484.Height.ComplexFactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

noncomputable def pairRealShiftPullN7 {F S I D : Type} [Field F] [NumberField F]
    [AddCommGroup I] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {m exponent c : ℕ} {R : ℝ}
    {letters : S → Matrix (D × Multiplicative I) (D × Multiplicative I) F}
    (input : CurveShiftInput m exponent c R letters) (p : S → S) :
    CurveShiftInput m exponent c R (fun s => letters (p s)) := by
  have optionEq (s : Option S) :
      Option.elim s 1 (fun t => letters (p t)) = Option.elim (s.map p) 1 letters := by
    cases s <;> rfl
  refine { input with row := ?_, block := ?_, harch := ?_, hfin := ?_ }
  · intro i
    refine jointEnvelope.mono (input.row i) ?_ le_rfl
    rintro z ⟨s,k,r,rfl⟩
    exact ⟨s.map p,k,r,by rw [optionEq]⟩
  · intro s i j hij
    rw [optionEq]
    exact input.block _ i j hij
  · intro l s i hi k r
    rw [optionEq]
    exact input.harch l _ i hi k r
  · intro incidence f hf inj
    obtain ⟨b,hb,cost,hfin⟩ := input.hfin f hf inj
    refine ⟨b,hb,cost,?_⟩
    intro l s i hi k r
    rw [optionEq]
    exact hfin l _ i hi k r

noncomputable def pairRealSingleShiftN7 {K F I S : Type} [Field K] [Field F]
    [NumberField F] [Algebra K F] [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)]
    {d N m J exponent c : ℕ} [NeZero N] {R : ℝ}
    (slot : S)
    (W : Fin d → Unit × P J₀ → MvPolynomial (Unit × P J₀) K)
    (q : S × BoundedFrequency d m → MvPolynomial (Unit × P J₀) K)
    (point : Multiplicative (Fin d → ZMod N) → Unit → P J₀ → F)
    (input : CurveShiftInput (D:=JetIndex d J) (I:=Fin d → ZMod N) m exponent c R
      (fun u : S × BoundedFrequency d m => productJet J (fun y =>
        jetAtPoint (denom J₀) W q (point y) u))) :
    CurveShiftInput (D:=JetIndex d J) (I:=Fin d → ZMod N) m exponent c R
      (fun u : S × BoundedFrequency d m => productJet J (fun y =>
        jetAtPoint (denom J₀) W (fun t : S × BoundedFrequency d m => q (slot,t.2))
          (point y) u)) :=
  pairRealShiftPullN7 input (fun u => (slot,u.2))

#print axioms pairRealShiftPullN7
#print axioms pairRealSingleShiftN7
end Q484.JointCrystal
