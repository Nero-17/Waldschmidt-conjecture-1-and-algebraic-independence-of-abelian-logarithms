import Q484.JointCrystal.Entry75CMIndexSquare22
import Q484.Crystal.ExceptionNeroFirstManyQuotients
import Q484.Crystal.ExceptionNeroFirstBostLie
import Q484.Crystal.ExceptionNeroFirstCMIndexRead
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.JointCrystal Q484.Spectral Q484.OneEquation
open scoped Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

open Q484.MixedSlots Q484.Height WeierstrassCurve.Affine
theorem firstManyLieQuotients (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] {F K α D : Type} [Field F] [NumberField F] [Algebra F ℂ]
    [Field K] [CharZero K] [Algebra k K] [IsScalarTower ℚ k K] [IsAlgClosed K]
    [Ring D] [Algebra ℚ D] (N : α → D → Frame K) (t : Finset α) (e : Fin t.card ≃ ↥t)
    (ρ : D →ₐ[ℚ] Frame K) (ζ j : D) (U : α → Frame K)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hj : j * ζ = ζ ^ 2 * j) (hs : j ^ 2 = -1)
    (det : ∀ i, (U i).det = 1) (inter : ∀ i x, U i * N i x = ρ x * U i)
    (w : F) (hw : w^2 = -3)
    (δ : ℂ) (hd : δ ≠ 0)
    {L₀ : Type} [Field L₀] [Algebra F L₀] [DecidableEq L₀] [Algebra L₀ ℂ] [IsScalarTower F L₀ ℂ] {E : Fin 3 → WeierstrassCurve.Affine F}
    (ref : ∀ i, CurveBetti (E i) L₀)
    (hli : ∀ i, LinearIndependent ℝ ![(ref i).Λ (1,0),(ref i).Λ (0,1)])
    (o : Fin 3)
    (rot : Point (((E o).baseChange L₀).baseChange ℂ) →+
      Point (((E o).baseChange L₀).baseChange ℂ))
    (hrot : ∀ z, (ref o).exp (((algebraMap F ℂ w - 1)/2)*z) = rot ((ref o).exp z))
    (hΩ₀ : (threeShiftPeriods ref hli o).det = δ)
    (Λ q : Fin t.card → ℤ × ℤ →+ ℂ)
    (Λ' q' : Fin t.card × Fin 4 → ℤ × ℤ →+ ℂ)
    (inj : ∀ l, Function.Injective (Λ' l))
    (hΩ : ∀ i, (!![Λ i (1,0),Λ i (0,1);q i (1,0),q i (0,1)] : M₂).det = δ)
    (hΩ' : ∀ l, (!![Λ' l (1,0),Λ' l (0,1);q' l (1,0),q' l (0,1)] : M₂).det = δ)
    (A : Fin t.card × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (B : Fin t.card × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (R : Fin t.card × Fin 4 → Matrix (Fin 2) (Fin 2) ℤ)

    (scale : ∀ l, (R l).map (Int.castRingHom ℚ) = (firstQuotientScale l.2 : ℚ) • B l)
    (idx : ∀ l, (R l).det = (firstQuotientScale l.2 : ℤ)^2)
    (lift : ∀ (l : Fin t.card × Fin 4), ∀ x y : ℤ, algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0) * Λ l.1 (x,y) =
      Λ' l (R l 0 0*x + R l 0 1*y,R l 1 0*x + R l 1 1*y))
    (b : ∀ l, A l 0 1 = 0)
    (G : Fin t.card → Type) (H : Fin t.card × Fin 4 → Type)
    [∀ i, AddCommGroup (G i)] [∀ l, AddCommGroup (H l)]
    (ex : ∀ i, ℂ × ℂ →+ G i) (ey : ∀ l, ℂ × ℂ →+ H l)
    (df : Fin t.card × Fin 4 → (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ))
    (per : ∀ (l : Fin t.card × Fin 4) z, ex l.1 z = 0 → ey l (df l z) = 0)
    (col₀ : ∀ l, df l (1,0) = (algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0),
        algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 1 0)))
    (col₁ : ∀ l, df l (0,1) = (0,algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 1 1)))
    (source : ∀ i v, ex i (Λ i v,q i v) = 0)
    (target : ∀ l z r, ey l (z,r) = 0 ↔ ∃ v, Λ' l v = z ∧ q' l v = r)
    (σ : F →+* K)
    (diag : ρ (2*ζ+1) = !![σ w,0;0,-σ w])
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (V : Fin t.card × Fin 4 → Frame K)
    (natural : ∀ l, V l * ((firstQuotientScale l.2 : F) • A l).map σ =
      ρ (firstQuotientArrow (2*ζ+1) j l.2) * U (e l.1))
    (fixed : firstFixedWindows V δ
      (fun l => !![Λ' l (1,0),Λ' l (0,1);q' l (1,0),q' l (0,1)])
      (threeShiftPeriods ref hli o) A B σ) :
    ((3*t.card : ℕ) : Cardinal) ≤ Algebra.trdeg k (periodField k (endoEntries N) t) := by
  have hdp (l : Fin t.card × Fin 4) : 0 < firstQuotientScale l.2 := by
    have h (j : Fin 4) : 0 < firstQuotientScale j := by fin_cases j <;> decide
    exact h _
  let Ω := fun i => (!![Λ i (1,0),Λ i (0,1);q i (1,0),q i (0,1)] : M₂)
  let Ω' := fun l => (!![Λ' l (1,0),Λ' l (0,1);q' l (1,0),q' l (0,1)] : M₂)
  have period (l : Fin t.card × Fin 4) :
      (A l).map (algebraMap F ℂ) * Ω l.1 = Ω' l * (B l).map (Rat.castHom ℂ) :=
    firstBostLie (algebraMap F ℂ) (ex l.1) (ey l) (df l)
      (LinearEquiv.refl ℂ _) (LinearEquiv.refl ℂ _) (per l) (A l) (B l) (R l)
      (firstQuotientScale l.2) (hdp l) (scale l) (col₀ l) (col₁ l) (b l) (Λ l.1) (q l.1) (Λ' l) (q' l)
      (inj l) (lift l) (source l.1) (target l)
  have hB := fun l => firstIndex (R l) (B l) (firstQuotientScale l.2) (hdp l) (scale l) (idx l)
  have ha := fun l => firstIntegral (algebraMap F ℂ) (A l) (B l) (Ω l.1) (Ω' l) δ hd
    (hΩ l.1) (hΩ' l) (hB l) (period l)
  have hw' : (algebraMap F L₀ w)^2 = -3 := by
    rw [← map_pow,hw,map_neg,map_ofNat]
  have hcast : algebraMap L₀ ℂ (algebraMap F L₀ w) = algebraMap F ℂ w :=
    (IsScalarTower.algebraMap_apply F L₀ ℂ w).symm
  obtain ⟨r,_,cm,_,_⟩ := entry75CMIndexSquare22 ref hli o (algebraMap F L₀ w) hw' rot
    (by rw [hcast]; exact hrot)
  rw [hcast] at cm
  exact firstManyQuotients k N t e ρ ζ j U hζ hj hs det inter w hw δ hd Ω Ω'
    (threeShiftPeriods ref hli o) A B hΩ ha hB period
    ((1 + (2 : ℕ) • r).map (Int.castRingHom ℚ)) hΩ₀ cm σ diag flux seed V natural fixed
#print axioms firstManyLieQuotients
end Q484.Crystal.NeroFirstCopy


