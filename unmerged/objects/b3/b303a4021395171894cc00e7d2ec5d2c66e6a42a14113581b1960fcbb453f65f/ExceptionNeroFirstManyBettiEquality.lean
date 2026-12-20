import Q484.Crystal.ExceptionNeroFirstManyBettiQuotients
import Q484.Crystal.ExceptionNeroFirstManyEquality
import Q484.Crystal.ExceptionNeroFirstBettiRotation
import Q484.Crystal.ExceptionNeroFirstPeriodKill
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.JointCrystal Q484.Spectral Q484.OneEquation
open scoped Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

open Q484.MixedSlots Q484.Height WeierstrassCurve.Affine
theorem firstManyBettiEquality (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] {F K α D : Type} [Field F] [NumberField F] [Algebra F ℂ]
    [Field K] [CharZero K] [Algebra k K] [IsScalarTower ℚ k K] [IsAlgClosed K]
    [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] (dim : Module.finrank ℚ D = 4) (N : α → D → Frame K) (t : Finset α) (e : Fin t.card ≃ ↥t)
    (ρ : D →ₐ[ℚ] Frame K) (ζ j : D) (U : α → Frame K)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hj : j * ζ = ζ ^ 2 * j) (hs : j ^ 2 = -1)
    (det : ∀ i, (U i).det = 1) (inter : ∀ i x, U i * N i x = ρ x * U i)
    (w : F) (hw : w^2 = -3)
    (δ : ℂ) (hd : δ ≠ 0)
    {L₀ : Type} [Field L₀] [Algebra F L₀] [DecidableEq L₀] [Algebra L₀ ℂ] [IsScalarTower F L₀ ℂ] {E : Fin 3 → WeierstrassCurve.Affine F}
    (ref : ∀ i, CurveBetti (E i) L₀)
    (hli : ∀ i, LinearIndependent ℝ ![(ref i).Λ (1,0),(ref i).Λ (0,1)])
    (o : Fin 3)
    (root : ℂ) (hroot : root^2+root+1 = 0) (hwroot : algebraMap F ℂ w = 1+2*root)
    (model : pairCMShortModelN6 ref hli o root)
    (hΩ₀ : (threeShiftPeriods ref hli o).det = δ)
    {Y : Fin t.card → WeierstrassCurve.Affine F}
    {Z : Fin t.card × Fin 4 → WeierstrassCurve.Affine F}
    (bet : ∀ i, CurveBetti (Y i) L₀) (out : ∀ l, CurveBetti (Z l) L₀)
    (q : Fin t.card → ℤ × ℤ →+ ℂ) (q' : Fin t.card × Fin 4 → ℤ × ℤ →+ ℂ)
    (u : ∀ l : Fin t.card × Fin 4, Point ((Y l.1).baseChange L₀) →+ Point ((Z l).baseChange L₀))
    (v : ∀ l : Fin t.card × Fin 4, Point (((Y l.1).baseChange L₀).baseChange ℂ) →+
      Point (((Z l).baseChange L₀).baseChange ℂ))
    (compat : ∀ l x, complexPointEmbedding (Z l) L₀ (u l x) =
      v l (complexPointEmbedding (Y l.1) L₀ x))
    (degree : ∀ l, Nat.card (u l).ker = firstQuotientScale l.2 ^ 2)
    (orient : ∀ i, 0 < ((bet i).Λ (1,0) / (bet i).Λ (0,1)).im)
    (orient' : ∀ l, 0 < ((out l).Λ (1,0) / (out l).Λ (0,1)).im)
    (hΩ : ∀ i, (!![(bet i).Λ (1,0),(bet i).Λ (0,1);q i (1,0),q i (0,1)] : M₂).det = δ)
    (hΩ' : ∀ l, (!![(out l).Λ (1,0),(out l).Λ (0,1);q' l (1,0),q' l (0,1)] : M₂).det = δ)
    (A : Fin t.card × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (B : Fin t.card × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (R : Fin t.card × Fin 4 → Matrix (Fin 2) (Fin 2) ℤ)

    (scale : ∀ l, (R l).map (Int.castRingHom ℚ) = (firstQuotientScale l.2 : ℚ) • B l)
    (uniform : ∀ l z, v l ((bet l.1).exp z) =
      (out l).exp (algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0)*z))
    (lift : ∀ (l : Fin t.card × Fin 4), ∀ x y : ℤ, algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0) * (bet l.1).Λ (x,y) =
      (out l).Λ (R l 0 0*x + R l 0 1*y,R l 1 0*x + R l 1 1*y))
    (b : ∀ l, A l 0 1 = 0)
    (G : Fin t.card → Type) (H : Fin t.card × Fin 4 → Type)
    [∀ i, AddCommGroup (G i)] [∀ l, AddCommGroup (H l)]
    (ex : ∀ i, ℂ × ℂ →+ G i) (ey : ∀ l, ℂ × ℂ →+ H l)
    (df : Fin t.card × Fin 4 → (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ))
    (per : ∀ (l : Fin t.card × Fin 4) z, ex l.1 z = 0 → ey l (df l z) = 0)
    (col₀ : ∀ l, df l (1,0) = (algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0),
        algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 1 0)))
    (col₁ : ∀ l, df l (0,1) = (0,algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 1 1)))
    (source : ∀ i v, ex i ((bet i).Λ v,q i v) = 0)
    (target : ∀ l z r, ey l (z,r) = 0 ↔ ∃ v, (out l).Λ v = z ∧ q' l v = r)
    (σ : F →+* K)
    (diag : ρ (2*ζ+1) = !![σ w,0;0,-σ w])
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (V : Fin t.card × Fin 4 → Frame K)
    (natural : ∀ l, V l * ((firstQuotientScale l.2 : F) • A l).map σ =
      ρ (firstQuotientArrow (2*ζ+1) j l.2) * U (e l.1))
    (fixed : firstFixedWindows V δ
      (fun l => !![(out l).Λ (1,0),(out l).Λ (0,1);q' l (1,0),q' l (0,1)])
      (threeShiftPeriods ref hli o) A B σ) :
    Algebra.trdeg k (periodField k (endoEntries N) t) = ((3*t.card : ℕ) : Cardinal) := by
  obtain ⟨rot,hrot⟩ := firstBettiRotation ref hli o w root hroot hwroot model
  have kill : ∀ l y, v l y = 0 → firstQuotientScale l.2 ^ 2 • y = 0 := by
    intro l y hy
    have pos : 0 < Nat.card (u l).ker := by
      rw [degree l]
      exact pow_pos (show 0 < firstQuotientScale l.2 from
        (show ∀ i, 0 < firstQuotientScale i by decide) l.2) 2
    rw [← degree l]
    exact firstPeriodKill (bet l.1) (out l) (u l) (v l) (compat l) _
      (uniform l) (R l) (lift l) pos y hy
  apply le_antisymm
  · exact firstQuaternionUpper k N t ρ ζ j U hζ hj hs det inter w hw σ diag
      (firstQuaternionBasis ρ ζ j hζ hj hs w hw σ diag dim)
  · exact firstManyBettiQuotients k N t e ρ ζ j U hζ hj hs det inter w hw δ hd
      ref hli o rot hrot hΩ₀ bet out q q' u v compat kill degree orient orient'
      hΩ hΩ' A B R scale uniform lift b G H ex ey df per col₀ col₁ source target
      σ diag flux seed V natural fixed
#print axioms firstManyBettiEquality
end Q484.Crystal.NeroFirstCopy
