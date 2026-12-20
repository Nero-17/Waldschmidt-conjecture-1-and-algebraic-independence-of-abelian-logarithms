import Q484.JointCrystal.CurveBoxPhase
import Q484.Compression.GridLabels

namespace Q484.JointCrystal
open Q484.Compression Q484.Smooth Q484.Readout
variable {K : Type} [Field K] {d N : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem manyNodeConjugate (M : Matrix (Fin d) (Fin d) (ZMod N)) (hM : IsUnit M)
    (κ : (ZMod N)ˣ) (τ : K →+* ℂ) (ζ : K) (hζ : τ ζ = ZMod.stdAddChar κ.val)
    (χ₀ : G → G →* Kˣ)
    (hformula : ∀ x y : G, (χ₀ x y : K) = ζ ^ (∑ i, x.toAdd i * y.toAdd i).val)
    (u : Fin d → ℤ) (g : G)
    (H : AddSubgroup (Fin d → ZMod N))
    (hg : curveBoxTransport M hM g.toAdd ∈ H) :
    τ (globalShiftChar χ₀ (curveBoxDual M hM κ) (curveBoxDual_bijective M hM κ)
      (fun i => (u i : ZMod N)) g : K) =
      gridLabel H u ⟨curveBoxTransport M hM g.toAdd,hg⟩ := by
  rw [curveBoxPhase M hM κ τ ζ hζ χ₀ hformula,curvePhaseGrid]
  change ZMod.stdAddChar _ = ∏ i, ZMod.stdAddChar ((u i : ZMod N) * curveBoxTransport M hM g.toAdd i)
  rw [AddChar.map_sum_eq_prod]

end Q484.JointCrystal
