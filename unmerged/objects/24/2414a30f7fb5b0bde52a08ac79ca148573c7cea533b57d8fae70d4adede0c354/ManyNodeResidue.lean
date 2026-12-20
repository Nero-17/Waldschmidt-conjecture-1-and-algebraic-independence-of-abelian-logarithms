import Q484.JointCrystal.ManyNodeJetOrder
import Q484.JointCrystal.CurveBoxPhase
import Q484.Readout.ShiftResidue
namespace Q484.JointCrystal
open Q484.Crystal Q484.Readout Q484.Smooth Q484.Arch Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {I J : Type} {d N : ℕ} [NeZero N] (h : Fin d ≃ Col I J) (i : I)
    (a : ℤ) (m : Option (Fin 2) → Fin 2 → ℤ)

def manyNodeFrequency : Fin d → ℤ :=
  Pi.single (h.symm .scalar) a -
    (∑ t, Pi.single (h.symm (.log i t)) (m none t)) +
    ∑ j, ∑ t, Pi.single (h.symm (.moving t j)) (m (some j) t)

theorem manyNodeResidue (x : Fin d → ZMod N) :
    gridCharacterResidue a m (curveMarkedSource h i x) =
      ∑ j, (manyNodeFrequency h i a m j : ZMod N) * x j := by
  let f : (Fin d → ℤ) →+ ZMod N := {
    toFun := fun z => ∑ j, (z j : ZMod N) * x j
    map_zero' := by simp
    map_add' := by intros; simp [add_mul,Finset.sum_add_distrib] }
  have hs (j : Fin d) (z : ℤ) : f (Pi.single j z) = (z : ZMod N) * x j := by
    simp [f,Pi.single_apply,ite_mul]
  change _ = f (manyNodeFrequency h i a m)
  rw [manyNodeFrequency,map_add,map_sub,map_sum,map_sum,hs]
  simp only [map_sum,hs,gridCharacterResidue,curveMarkedSource,curveBoxPair,curveBoxColumn,
    Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,ZMod.natCast_zmod_val,sub_eq_add_neg]

local notation "G" => Multiplicative (Fin d → ZMod N)

theorem manyNodeResiduePhase {K : Type} [Field K]
    (M : Matrix (Fin d) (Fin d) (ZMod N)) (hM : IsUnit M)
    (κ : (ZMod N)ˣ) (τ : K →+* ℂ) (ζ : K) (hζ : τ ζ = ZMod.stdAddChar κ.val)
    (χ : G → G →* Kˣ)
    (hχ : ∀ x y : G, (χ x y : K) = ζ ^ (∑ j, x.toAdd j * y.toAdd j).val)
    (y : G) :
    Complex.exp (2 * Real.pi * Complex.I *
      (gridCharacterResidue a m (curveMarkedSource h i (curveBoxTransport M hM y.toAdd))).val / N) =
    τ (globalShiftChar χ (curveBoxDual M hM κ) (curveBoxDual_bijective M hM κ)
      (fun j => (manyNodeFrequency h i a m j : ZMod N)) y : K) := by
  rw [curveBoxPhase M hM κ τ ζ hζ χ hχ,curvePhaseGrid,manyNodeResidue,
    ZMod.stdAddChar_apply,ZMod.toCircle_apply]
  congr 1

#print axioms manyNodeResiduePhase
end
end Q484.JointCrystal
