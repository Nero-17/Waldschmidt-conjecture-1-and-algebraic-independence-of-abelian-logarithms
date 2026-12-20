import Q484.ChartPhysical.DivisionLeft
import Q484.MixedFull.MixedGridWave
import Q484.MixedFull.ProductJet
namespace Q484.QuantTheta
open Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut
open Q484.ChartPhysical
open scoped Classical Fin.CommRing Matrix
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [Fintype A] [DecidableEq A]
  {d N J k m : ℕ} [NeZero N] {β F : Type} [Field F]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "Y" => JetIndex d J × FullGrid A N
local notation "X" => JetIndex d J × G

def mixedMode (e : Fin d ≃ Letter A) (M : Matrix (Fin d) (Fin d) ℂ)
    (w : BoundedFrequency d m) (y : FullGrid A N) (a : Fin d → ℕ) :=
  realPhase (gridPoint (fullGridEquiv A N y ∘ e)) (-w.val) *
    ∏ i, (M *ᵥ (fun j => -(w.val j : ℂ))) i ^ a i / ((a i).factorial : ℂ)

theorem mixedLeftIdeal (e : Fin d ≃ Letter A) (M : Matrix (Fin d) (Fin d) ℂ)
    (τ : F →+* ℂ) (ζ : F) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (χ : G → G →* Fˣ)
    (hχ : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (r : Fin k × β) (w : BoundedFrequency d m) (J : ℕ) :
    let ix := Equiv.prodCongr (Equiv.refl (JetIndex d J)) (mixedOrder e N)
    (productJet J (mixedMode (N:=N) e M w)).submatrix ix ix =
      frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective (fun _ => M) J r w := by
  intro ix
  let u := fun i => -(w.val i : ZMod N)
  let q : G ≃ (Fin d → ZMod N) := Equiv.ofBijective (divisionQ r) (divisionQ_bijective r)
  have hq : (q.symm u).toAdd = u := q.apply_symm_apply _
  have hp (g : G) (a : Fin d → ℕ) :
      mixedMode e M w (mixedOrder e N g) a =
        τ (globalShiftChar χ (divisionQ r) (divisionQ_bijective r) u g : F) *
          ∏ i, (M *ᵥ
            (fun j => -(w.val j : ℂ))) i ^ a i / ((a i).factorial : ℂ) := by
    have hpoint : fullGridEquiv A N (mixedOrder e N g) ∘ e = residuePoint g.toAdd := by
      have eq := ((mixedResidue d N).apply_symm_apply (fullGridEquiv A N (mixedOrder e N g) ∘ e)).symm
      change _ = residuePoint (gridEncoding e N (mixedOrder e N g)) at eq
      exact eq.trans (congrArg residuePoint ((gridEncoding e N).apply_symm_apply _))
    have hc : τ (globalShiftChar χ (divisionQ r) (divisionQ_bijective r) u g : F) =
        ZMod.stdAddChar (dotProduct u g.toAdd) := by
      change τ (χ (q.symm u) g : F) = _
      rw [hχ, hq, map_pow, divisionRoot_exp τ ζ hζ, shiftStandard]
    rw [mixedMode, hpoint, residuePhase, hc]
    simp only [Pi.neg_apply, Int.cast_neg, u]
  apply Matrix.ext
  rintro ⟨i,x⟩ ⟨j,y⟩
  change (if mixedOrder e N x = mixedOrder e N y ∧ j.val ≤ i.val then
      mixedMode e M w
        (mixedOrder e N y) (i.val - j.val) else 0) =
    (if x = y ∧ j.val ≤ i.val then
      τ (globalShiftChar χ (divisionQ r) (divisionQ_bijective r) u y : F) *
        ∏ a, (M *ᵥ
          (fun b => -(w.val b : ℂ))) a ^ ((i.val - j.val) a) /
            (((i.val - j.val) a).factorial : ℂ) else 0)
  simp only [(mixedOrder e N).injective.eq_iff, hp]


#print axioms mixedLeftIdeal
end
end Q484.QuantTheta
