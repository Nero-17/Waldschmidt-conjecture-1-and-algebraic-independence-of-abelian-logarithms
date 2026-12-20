import Q484.SignedFull.SplitLocalized
import Q484.CompareFull.Localized
import Q484.CompareFull.PhysicalRelabel

namespace Q484.CompareFull.Split
open Q484.TraceNext
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

theorem LocalizedLetters.toCommon {k₁ d m : ℕ} {D E : ℝ}
    {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
    {S : AddSubgroup ((Fin k₁ → Fin d) → ZMod (m^k₁))}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k₁)))ˣ}
    {direction : (Fin k₁ → Fin d) → ℂ}
    {Ξ F : Type} [Field F] {τ : F →+* ℂ}
    {I : Type} [Fintype I] [DecidableEq I] {letters₀ : Ξ → Matrix I I F}
    {H b N₀ s₀ : ℕ}
    (hlocal : LocalizedLetters D E target power K Cside C S g direction τ I letters₀ H b N₀ s₀)
    (hR : 1 ≤ smoothR m) (hn : 0 ≤ D) :
    Q484.CompareFull.LocalizedLetters D E target power K (max Cside C) S g direction τ I letters₀ H b N₀ s₀ := by
  intro result applyCommon
  refine hlocal result ?_
  intro R₁ α a₀ n J J₀ N count β k G _ _ _ _ _ s P W₀ P₁ F₁ I₁ Y₁ T₁ X₀
    κ letters Z hindex shift reg M₀ D' hDM h hem hdir hM hD e B hB
    qG hqG q' χ hχ enum hside l₀ hsign Cell cell mat hdiam hcell hmat left right
  have hP : 0 ≤ P := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hn _)
  refine applyCommon (G := G) s κ letters hindex shift reg M₀ D' hDM h hem hdir hM hD e B hB
    qG hqG χ hχ enum ?_ l₀ hsign cell mat hdiam hcell ?_ left right
  · exact hside.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR (le_max_left _ _)) hP)
  · intro l i j
    exact (hmat l i j).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (le_max_right _ _)) hP))
#print axioms LocalizedLetters.toCommon
end Q484.CompareFull.Split
