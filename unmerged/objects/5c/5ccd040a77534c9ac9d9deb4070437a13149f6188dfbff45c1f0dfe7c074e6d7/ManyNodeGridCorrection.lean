import Q484.HeightFull.GridPeriodCenter
import Q484.HeightComplex.PointGrid
import Q484.HeightComplex.ModeIdeal
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal
open Q484.Smooth Q484.Mixed Q484.FourierCut Q484.Arch Q484.Readout Q484.ChartPhysical
noncomputable section
set_option maxHeartbeats 1400000
variable {d N : ℕ} [NeZero N] {I F : Type} [LinearOrder I] [Field F]
local notation "Lab" => Labels (upperMarks (I := I))
theorem manyNodeGridCorrection
    (f : Col I (PairIndex I) ≃ Fin d) (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (b : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ) (y : Fin d → ZMod N)
    (τ : F →+* ℂ) (ζ : F) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (E : EllipticChart Lab) (v : Values (F := F) Lab) (i : I) (j : upperMarks i) :
    let A := periodForms ((modeColumns I).trans f) (fullPeriods f Ω b γ) (columnFlip ∘ f.symm)
    let p := fun l => (Q484.FourierCut.gridPoint (residuePoint y) l : ℂ)
    let t : PairIndex I := ⟨(i,j.val),j.property⟩
    GridValues τ v A E p →
    τ (v.Y (.inl i) j * ζ ^ (y (f (.center t))).val) =
      Complex.exp (((y (f .scalar)).val : ℂ) * (γ t / N)) *
       (E.s (.inl i) j * E.S (A.z (.inl i) p + E.q (.inl i) j) /
        (E.S (A.z (.inl i) p) * E.S (E.q (.inl i) j)) *
        Complex.exp (-(A.t (.inl i) p * E.q (.inl i) j))) := by
  intro A p t hv
  have hγ : A.γ (.inl i) j p =
      ((y (f .scalar)).val : ℂ) * (γ t / N) +
      modeTau * (-(↑(y (f (.center t))).val : ℂ)) / N :=
    gridPeriodCenter f Ω b γ y (.inl i) j
  have hχ : Complex.exp (modeTau * (-(↑(y (f (.center t))).val : ℂ)) / N) =
      ZMod.stdAddChar (-(y (f (.center t)))) := gridPeriodCenterExp f y t
  rw [map_mul,hv.torus (.inl i) j,map_pow,divisionRoot_exp τ ζ hζ,shiftStandard]
  simp only [FrameForms.values,EllipticChart.values,hγ,Complex.exp_add,hχ]
  have hcancel : ZMod.stdAddChar (-(y (f (.center t)))) * ZMod.stdAddChar (y (f (.center t))) = 1 := by
    rw [← AddChar.map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one]
  conv_rhs => rw [← mul_one (Complex.exp _),← hcancel]
  ring
#print axioms manyNodeGridCorrection
end
end Q484.JointCrystal
