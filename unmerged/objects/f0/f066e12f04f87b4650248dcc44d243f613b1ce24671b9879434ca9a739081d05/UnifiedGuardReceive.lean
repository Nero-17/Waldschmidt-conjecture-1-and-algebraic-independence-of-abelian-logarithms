import Q484.HeightComplex.ModeRows
import Q484.CompareFull.PrincipalNorm
import Q484.Katz.Entry77RowCut

namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth
open Q484.Readout Q484.FourierCut Q484.ChartPhysical Q484.Katz Q484.Tensor Q484.Quant
open scoped Classical Matrix
set_option maxHeartbeats 1400000

variable {d N J k m n : ℕ} [NeZero N] {β F W T : Type} [Field F]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "A₀" => JetIndex d J × G

theorem unifiedGuardReceive (M : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (τ : F →+* ℂ) (ζ : F) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (support : BoundedFrequency d m → (Fin d → ℕ) → Finset T)
    (coeff : BoundedFrequency d m → (Fin d → ℕ) → T → F)
    (words : BoundedFrequency d m → (Fin d → ℕ) → T → List W)
    (pure : G → W → F)
    (bad : Fin k × β → BoundedFrequency d m → Finset G)
    {deleted : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : ∀ r w, Fintype.card (JetIndex d J) * (bad r w).card ≤ deleted)
    (hrow : ∀ r w, ∀ y ∉ bad r w, ∀ j, (∑ i, j i) < J →
      ‖jetLetter (support w j) (τ ∘ coeff w j) (words w j) (τ ∘ pure y) -
        hpMode (M r.1) w y.toAdd j‖ ≤ ε)
    (χ : G → G →* Fˣ) (hχ : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (idx : Fin n ≃ Fin k × β × Fin d)
    {B H z : ℝ} (hM : ∀ a i j, ‖M a i j‖ ≤ B)
    (hb : 1 ≤ B) (hH : 0 ≤ H) (hr : (d:ℝ)*(B*m) ≤ Real.exp H)
    (hz : Real.exp ((J:ℝ)*H) ≤ z) :
    let a := fun u y j => entry77Expand (support u j) (coeff u j) (words u j) (pure y)
    (∀ (r : Fin k × β) (w : BoundedFrequency d m),
      ∃ D E : Matrix A₀ A₀ ℂ, (productJet J (a w)).map τ =
        frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
          (fun t => M t.1) J r w + D + E ∧
        D.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ ε) ∧
    ∀ (ι : Fin k ↪ Fin n) (w : Fin k → ℤ), (∀ a, (w a).natAbs ≤ m) →
      ∀ a i j, ‖globalShiftIdeal τ J (fun _ => χ) divisionQ divisionQ_bijective
        (fun t => M t.1) idx (activeShift ι w) a i j‖ ≤ z := by
  intro a
  constructor
  · refine hpLeftRows M τ ζ hζ (fun u y => a u.2 (Multiplicative.ofAdd y)) bad hε hbad ?_ χ hχ
    intro r w y hy j hj
    unfold a
    rw [entry77Expand_map]
    exact hrow r w y hy j hj
  · intro ι w hw
    exact principalShiftNorm τ J (fun _ => χ) divisionQ divisionQ_bijective
      (fun t => M t.1) idx ι w hw (fun t => hM t.1) hb hH hr hz

#print axioms unifiedGuardReceive
end Q484.Height
