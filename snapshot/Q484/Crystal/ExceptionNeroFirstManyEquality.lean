import Q484.Crystal.ExceptionNeroFirstManyQuotients
import Q484.Crystal.ExceptionNeroFirstQuaternionBasis
import Q484.Crystal.ExceptionNeroFirstQuaternionUpper
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.JointCrystal Q484.Spectral Q484.OneEquation
open scoped Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

theorem firstManyEquality (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] {F K α D : Type} [Field F] [NumberField F] [Algebra F ℂ]
    [Field K] [CharZero K] [Algebra k K] [IsScalarTower ℚ k K] [IsAlgClosed K]
    [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] (dim : Module.finrank ℚ D = 4) (N : α → D → Frame K) (t : Finset α) (e : Fin t.card ≃ ↥t)
    (ρ : D →ₐ[ℚ] Frame K) (ζ j : D) (U : α → Frame K)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hj : j * ζ = ζ ^ 2 * j) (hs : j ^ 2 = -1)
    (det : ∀ i, (U i).det = 1) (inter : ∀ i x, U i * N i x = ρ x * U i)
    (w : F) (hw : w^2 = -3)
    (δ : ℂ) (hd : δ ≠ 0)
    (Ω : Fin t.card → M₂) (Ω' : Fin t.card × Fin 4 → M₂) (Ω₀ : M₂)
    (A : Fin t.card × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (B : Fin t.card × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (hΩ : ∀ i, (Ω i).det = δ) (ha₀ : ∀ l, (A l).det = 1)
    (hB : ∀ l, (B l).det = 1)
    (period : ∀ l, (A l).map (algebraMap F ℂ) * Ω l.1 = Ω' l * (B l).map (Rat.castHom ℂ))
    (C : Matrix (Fin 2) (Fin 2) ℚ) (hΩ₀ : Ω₀.det = δ)
    (cm : !![algebraMap F ℂ w,0;0,-algebraMap F ℂ w] * Ω₀ =
      Ω₀ * C.map (Rat.castHom ℂ))
    (σ : F →+* K)
    (diag : ρ (2*ζ+1) = !![σ w,0;0,-σ w])
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (V : Fin t.card × Fin 4 → Frame K)
    (natural : ∀ l, V l * ((firstQuotientScale l.2 : F) • A l).map σ =
      ρ (firstQuotientArrow (2*ζ+1) j l.2) * U (e l.1))
    (fixed : firstFixedWindows V δ Ω' Ω₀ A B σ) :
    Algebra.trdeg k (periodField k (endoEntries N) t) = ((3*t.card : ℕ) : Cardinal) := by
  apply le_antisymm
  · exact firstQuaternionUpper k N t ρ ζ j U hζ hj hs det inter w hw σ diag
      (firstQuaternionBasis ρ ζ j hζ hj hs w hw σ diag dim)
  · exact firstManyQuotients k N t e ρ ζ j U hζ hj hs det inter w hw δ hd Ω Ω' Ω₀ A B
      hΩ ha₀ hB period C hΩ₀ cm σ diag flux seed V natural fixed

#print axioms firstManyEquality
end Q484.Crystal.NeroFirstCopy
