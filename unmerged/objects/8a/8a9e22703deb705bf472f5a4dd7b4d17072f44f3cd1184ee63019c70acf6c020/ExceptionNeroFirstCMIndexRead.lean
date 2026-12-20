import Q484.Crystal.ExceptionNeroFirstCMRead
import Q484.Crystal.ExceptionNeroFirstIndex
import Q484.Crystal.ExceptionNeroFirstIntegral
import Q484.Crystal.ExceptionNeroFirstCMSquare
import Q484.Crystal.ExceptionNeroFirstCMGeometry
import Q484.Crystal.ExceptionNeroFirstOverKernel
import Q484.Crystal.ExceptionNeroFirstModeUnit
namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots
open Q484.OneEquation
open Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

open Q484.CompareFull Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Smooth Q484.Corners Q484.Compression

open Q484.MixedSlots Q484.Main Q484.Readout Q484.OneEquation Q484.Scales Filter MvPolynomial
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ


theorem firstCMIndexRead {L F K : Type} [Field L] [NumberField L] [Algebra L ℂ]
    [Field F] [NumberField F] [Algebra F ℂ] [Field K] [Algebra L F]
    [IsScalarTower L F ℂ] [Algebra L K] [IsAlgClosed K] {m : ℕ}
    (bar : L ≃+* L) (hb : ∀ x, bar (bar x) = x)
    (w₀ : L) (hw : bar w₀ = -w₀) (hsq : w₀^2 = -3)
    (basis : ∀ x : L, ∃ r s : ℚ, x = (r : L) + (s : L)*w₀)
    (δ : ℂ) (hd : δ ≠ 0)
    (Ω : Fin m → M₂) (Ω' : Fin m × Fin 4 → M₂) (Ω₀ : M₂)
    (A : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (B : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (hΩ : ∀ i, (Ω i).det = δ)
    (hΩ' : ∀ l, (Ω' l).det = δ)
    (R : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) ℤ)
    (d : Fin m × Fin 4 → ℕ) (hdp : ∀ l, 0 < d l)
    (scale : ∀ l, (R l).map (Int.castRingHom ℚ) = (d l : ℚ) • B l)
    (idx : ∀ l, (R l).det = (d l : ℤ)^2)
    (period : ∀ l, (A l).map (algebraMap F ℂ) * Ω l.1 = Ω' l * (B l).map (Rat.castHom ℂ))
    (C : Matrix (Fin 2) (Fin 2) ℚ)
    (hΩ₀ : Ω₀.det = δ)
    (cm : !![algebraMap L ℂ w₀,0;0,-algebraMap L ℂ w₀] * Ω₀ =
      Ω₀ * C.map (Rat.castHom ℂ))
    (σ : F →+* K) (s : Fin m → K) (hs : ∀ i, s i ≠ 0)
    (compat : ∀ z, σ (algebraMap L F z) = algebraMap L K z)
    (X : Fin m → NeroSL K)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (available : firstActualWindows w₀ δ Ω' Ω₀ A B σ s X) :
    normReadN6 bar w₀ X := by
  have hB := fun l => firstIndex (R l) (B l) (d l) (hdp l) (scale l) (idx l)
  have ha := fun l => firstIntegral (algebraMap F ℂ) (A l) (B l) (Ω l.1) (Ω' l) δ hd
    (hΩ l.1) (hΩ' l) (hB l) (period l)
  have hz : (algebraMap L ℂ w₀)^2 = -3 := by rw [← map_pow,hsq,map_neg,map_ofNat]
  have hC := firstCMSquare Ω₀ C _ hz (by rw [hΩ₀]; exact hd) cm
  exact firstCMRead bar hb w₀ hw hsq basis δ hd Ω Ω' Ω₀ A B hΩ ha hB period C hC hΩ₀ cm
    σ s hs compat X flux seed available

#print axioms firstCMIndexRead
end Q484.Crystal.NeroFirstCopy
