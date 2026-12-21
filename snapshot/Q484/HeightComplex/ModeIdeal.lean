import Q484.HeightComplex.ModeJet
namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open scoped Classical Matrix
set_option maxHeartbeats 1800000
variable {d N J k m : ℕ} [NeZero N] {β F : Type} [Field F]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem hpModeIdeal (M : Matrix (Fin d) (Fin d) ℂ)
    (τ : F →+* ℂ) (ζ : F) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (χ : G → G →* Fˣ)
    (hχ : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (r : Fin k × β) (w : BoundedFrequency d m) (J : ℕ) :
    productJet J (fun g : G => hpMode M w g.toAdd) =
      frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective (fun _ => M) J r w := by
  let u := fun i => -(w.val i : ZMod N)
  let q : G ≃ (Fin d → ZMod N) := Equiv.ofBijective (divisionQ r) (divisionQ_bijective r)
  have hq : (q.symm u).toAdd = u := q.apply_symm_apply _
  have hp (g : G) (a : Fin d → ℕ) :
      hpMode M w g.toAdd a =
        τ (globalShiftChar χ (divisionQ r) (divisionQ_bijective r) u g : F) *
          ∏ i, (M *ᵥ (fun j => -(w.val j : ℂ))) i ^ a i / ((a i).factorial : ℂ) := by
    have hc : τ (globalShiftChar χ (divisionQ r) (divisionQ_bijective r) u g : F) =
        ZMod.stdAddChar (dotProduct u g.toAdd) := by
      change τ (χ (q.symm u) g : F) = _
      rw [hχ, hq, map_pow, divisionRoot_exp τ ζ hζ, shiftStandard]
    rw [hpMode, residuePhase, hc]
    simp only [Pi.neg_apply, Int.cast_neg, u]
  apply Matrix.ext
  rintro ⟨i,x⟩ ⟨j,y⟩
  change (if x = y ∧ j.val ≤ i.val then hpMode M w y.toAdd (i.val - j.val) else 0) =
    (if x = y ∧ j.val ≤ i.val then
      τ (globalShiftChar χ (divisionQ r) (divisionQ_bijective r) u y : F) *
        ∏ a, (M *ᵥ (fun b => -(w.val b : ℂ))) a ^ ((i.val - j.val) a) /
            (((i.val - j.val) a).factorial : ℂ) else 0)
  rw [hp]

#print axioms hpModeIdeal
end Q484.Height
