import Q484.JointCrystal.ManyNodeShiftWord
import Q484.JointCrystal.CurveBoxPhase
namespace Q484.JointCrystal
open Q484.Smooth Q484.Arch Q484.Readout Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d N : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)
variable (M : Matrix (Fin d) (Fin d) (ZMod N)) (hM : IsUnit M)
  (D : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℤ)

def manyNodeAxisPhase (i : Fin d) (y : G) : ℂ :=
  ZMod.stdAddChar ((u i : ZMod N) * curveBoxTransport M hM y.toAdd i)

def manyNodeAxisFlow (i : Fin d) : Fin d → ℂ :=
  D *ᵥ Pi.single i (u i : ℂ)

theorem manyNodeAllFrequency {K : Type} [Field K]
    (κ : (ZMod N)ˣ) (τ : K →+* ℂ) (ζ : K) (hζ : τ ζ = ZMod.stdAddChar κ.val)
    (χ : G → G →* Kˣ)
    (hχ : ∀ x y : G, (χ x y : K) = ζ ^ (∑ j, x.toAdd j * y.toAdd j).val) :
    (Finset.univ.toList.map (manyNodeAxisPhase M hM u)).prod =
      (fun y => τ (globalShiftChar χ (curveBoxDual M hM κ) (curveBoxDual_bijective M hM κ)
        (fun i => (u i : ZMod N)) y : K)) ∧
    (Finset.univ.toList.map (manyNodeAxisFlow D u)).sum = D *ᵥ (fun i => (u i : ℂ)) := by
  constructor
  · rw [Finset.prod_map_toList]
    funext y
    rw [Finset.prod_apply,curveBoxPhase M hM κ τ ζ hζ χ hχ,curvePhaseGrid]
    unfold manyNodeAxisPhase
    generalize (Finset.univ : Finset (Fin d)) = s
    induction s using Finset.induction_on with
    | empty => simp [AddChar.map_zero_eq_one]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.prod_insert hi,AddChar.map_add_eq_mul,ih]
  · rw [Finset.sum_map_toList]
    unfold manyNodeAxisFlow
    rw [← Matrix.mulVec_sum]
    congr 1
    funext i
    simp [Finset.sum_apply,Pi.single_apply]

#print axioms manyNodeAllFrequency
end
end Q484.JointCrystal



