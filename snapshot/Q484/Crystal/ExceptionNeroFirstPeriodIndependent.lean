import Q484.Crystal.ExceptionNeroFirstCMRead
import Q484.Crystal.ExceptionNormTestN6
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

theorem firstPeriodIndependent (k : Type) [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] {L F K : Type} [Field L] [NumberField L] [Algebra L ℂ]
    [Field F] [NumberField F] [Algebra F ℂ] [Field K] [CharZero K] [Algebra k K] [IsScalarTower ℚ k K] [Algebra L F]
    [IsScalarTower L F ℂ] [Algebra L K] [IsAlgClosed K] [IsScalarTower ℚ L K] {m : ℕ}
    (bar : L ≃+* L) (hb : ∀ x, bar (bar x) = x)
    (w₀ : L) (hw : bar w₀ = -w₀) (hsq : w₀^2 = -3)
    (basis : ∀ x : L, ∃ r s : ℚ, x = (r : L) + (s : L)*w₀)
    (δ : ℂ) (hd : δ ≠ 0)
    (Ω : Fin m → M₂) (Ω' : Fin m × Fin 4 → M₂) (Ω₀ : M₂)
    (A : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (B : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (hΩ : ∀ i, (Ω i).det = δ) (ha : ∀ l, (A l).det = 1)
    (hB : ∀ l, (B l).det = 1)
    (period : ∀ l, (A l).map (algebraMap F ℂ) * Ω l.1 = Ω' l * (B l).map (Rat.castHom ℂ))
    (C : Matrix (Fin 2) (Fin 2) ℚ) (hC : C*C=(-3:ℚ) • 1)
    (hΩ₀ : Ω₀.det = δ)
    (cm : !![algebraMap L ℂ w₀,0;0,-algebraMap L ℂ w₀] * Ω₀ =
      Ω₀ * C.map (Rat.castHom ℂ))
    (σ : F →+* K) (s : Fin m → K) (hs : ∀ i, s i ≠ 0)
    (compat : ∀ z, σ (algebraMap L F z) = algebraMap L K z)
    (X : Fin m → NeroSL K)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (available : firstActualWindows w₀ δ Ω' Ω₀ A B σ s X) :
    AlgebraicIndependent k (neroEvenCoordsN6 X) :=
  normTestN6 k L bar hb w₀ hsq hw X
    (firstCMRead bar hb w₀ hw hsq basis δ hd Ω Ω' Ω₀ A B hΩ ha hB period C hC hΩ₀ cm
      σ s hs compat X flux seed available)

#print axioms firstPeriodIndependent
end Q484.Crystal.NeroFirstCopy
