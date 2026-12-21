import Q484.Crystal.ExceptionGeometricBounds
import Q484.Crystal.ExceptionNeroThree
import Q484.Crystal.ExceptionNeroEvenKernel
import Q484.Crystal.ExceptionNormTestN6
import Q484.Crystal.ExceptionNeroFirstCMIndexRead
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.JointCrystal Q484.Spectral Q484.OneEquation Module TensorProduct
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
variable {K α ι : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

theorem firstGeometricThree (M : α → ι → Frame K) (s : Finset α)
    (e : Fin s.card ≃ ↥s) (A : ι → Frame K)
    (spanA : Submodule.span K (Set.range A) = ⊤)
    (ha : ∀ d i j, A d i j ∈ Set.range (algebraMap k K))
    (X : Fin s.card → Frame K)
    {C R : Type} [AddCommGroup C] [Module K C] [AddCommGroup R] [Module K R]
    (rB : Basis (Fin 2) K R) (ref : C ≃ₗ[K] R) (u : ι → Module.End K C)
    (rA : ∀ d, A d = LinearMap.toMatrix rB rB
      (ref.toLinearMap.comp ((u d).comp ref.symm.toLinearMap)))
    (Q : α → Type) [∀ x, AddCommGroup (Q x)] [∀ x, Module k (Q x)]
    (dB : ∀ x, Basis (Fin 2) k (Q x))
    (moving : ∀ x, C ≃ₗ[K] (K ⊗[k] Q x))
    (rM : ∀ x d, M x d = LinearMap.toMatrix ((dB x).baseChange K) ((dB x).baseChange K)
      ((moving x).toLinearMap.comp ((u d).comp (moving x).symm.toLinearMap)))
    (rX : ∀ i, (X i).transpose = LinearMap.toMatrix rB ((dB (e i)).baseChange K)
      (ref.symm.trans (moving (e i))).toLinearMap)
    (cup : ∀ x, (K ⊗[k] Q x) →ₗ[K] (K ⊗[k] Q x) →ₗ[K] K)
    (alt : ∀ x z, cup x z z = 0)
    (target : ∀ x, cup x ((dB x).baseChange K 0) ((dB x).baseChange K 1) = 1)
    (norm : ∀ x, cup x (moving x (ref.symm (rB 0))) (moving x (ref.symm (rB 1))) = 1)
    {κ : Type} (N : α → κ → Frame K) (σ : α → κ ≃ ι)
    (V : α → Type) [∀ x, AddCommGroup (V x)] [∀ x, Module k (V x)]
    (bB : ∀ x, Basis (Fin 2) k (V x)) (pull : ∀ x, Q x ≃ₗ[k] V x)
    (W : α → Type) [∀ x, AddCommGroup (W x)] [∀ x, Module K (W x)]
    (src : ∀ x, W x ≃ₗ[K] (K ⊗[k] V x))
    (v : ∀ x, κ → Module.End K (W x)) (red : ∀ x, C →ₗ[K] W x)
    (rN : ∀ x d, N x d = LinearMap.toMatrix ((bB x).baseChange K) ((bB x).baseChange K)
      ((src x).toLinearMap.comp ((v x d).comp (src x).symm.toLinearMap)))
    (nat : ∀ x ∈ s, ∀ z, (pull x).toLinearMap.baseChange K (moving x z) = src x (red x z))
    (comm : ∀ x ∈ s, ∀ d z, v x d (red x z) = red x (u (σ x d) z))
    {L F : Type} [Field L] [NumberField L] [Algebra L ℂ]
    [Field F] [NumberField F] [Algebra F ℂ] [Algebra L F]
    [IsScalarTower L F ℂ] [Algebra L K] [IsAlgClosed K] [IsScalarTower ℚ L K]
    (bar : L ≃+* L) (hb : ∀ x, bar (bar x) = x)
    (w₀ : L) (hw : bar w₀ = -w₀) (hsq : w₀^2 = -3)
    (basis : ∀ x : L, ∃ r s : ℚ, x = (r : L) + (s : L)*w₀)
    (δ : ℂ) (hd : δ ≠ 0)
    (Ω : Fin s.card → M₂) (Ω' : Fin s.card × Fin 4 → M₂) (Ω₀ : M₂)
    (A₀ : Fin s.card × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (B : Fin s.card × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (hΩ : ∀ i, (Ω i).det = δ)
    (hΩ' : ∀ l, (Ω' l).det = δ)
    (R₀ : Fin s.card × Fin 4 → Matrix (Fin 2) (Fin 2) ℤ)
    (d : Fin s.card × Fin 4 → ℕ) (hdp : ∀ l, 0 < d l)
    (scale : ∀ l, (R₀ l).map (Int.castRingHom ℚ) = (d l : ℚ) • B l)
    (idx : ∀ l, (R₀ l).det = (d l : ℤ)^2)
    (period : ∀ l, (A₀ l).map (algebraMap F ℂ) * Ω l.1 = Ω' l * (B l).map (Rat.castHom ℂ))
    (C₀ : Matrix (Fin 2) (Fin 2) ℚ)
    (hΩ₀ : Ω₀.det = δ)
    (cm : !![algebraMap L ℂ w₀,0;0,-algebraMap L ℂ w₀] * Ω₀ =
      Ω₀ * C₀.map (Rat.castHom ℂ))
    (τ : F →+* K) (scaleK : Fin s.card → K) (hs : ∀ i, scaleK i ≠ 0)
    (compat : ∀ z, τ (algebraMap L F z) = algebraMap L K z)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (available : ∀ detX : ∀ i, (X i).det = 1,
      firstActualWindows w₀ δ Ω' Ω₀ A₀ B τ scaleK (fun i => ⟨X i,detX i⟩)) :
    Algebra.trdeg k (periodField k (endoEntries N) s) = ((3 * s.card : ℕ) : Cardinal) := by
  rw [exceptionQuotient k N M s σ (fun x => exceptionInversePullback (bB x) (dB x) (pull x))
    (by
      intro x hx d
      rw [rN, rM]
      exact exceptionComparisonSquare (bB x) (dB x) (pull x) (src x) (moving x) (red x)
        (nat x hx) (v x d) (u (σ x d)) (comm x hx d))]
  let Y := fun i => (X i).transpose
  have act (i : Fin s.card) := exceptionCrystalAction rB ((dB (e i)).baseChange K)
    ref (moving (e i)) u (cup (e i)) (alt (e i)) (target (e i)) (norm (e i))
  have detY : ∀ i, (Y i).det = 1 := by
    intro i
    unfold Y
    rw [rX]
    exact (act i).1
  have detX : ∀ i, (X i).det = 1 := fun i => (Matrix.det_transpose _).symm.trans (detY i)
  have inter : ∀ i d, Y i * A d = M (e i) d * Y i := by
    intro i d
    unfold Y
    rw [rX, rA, rM]
    exact (act i).2 d
  let Z : Fin s.card → NeroSL K := fun i => ⟨X i,detX i⟩
  have read := firstCMIndexRead bar hb w₀ hw hsq basis δ hd Ω Ω' Ω₀ A₀ B hΩ hΩ' R₀ d hdp
    scale idx period C₀ hΩ₀ cm τ scaleK hs compat Z flux seed (available detX)
  have hi : AlgebraicIndependent k (neroEvenEntry X) := normTestN6 k L bar hb w₀ hsq hw Z read
  exact exceptionNeroThree k M s e A spanA ha X detX inter (neroEvenKernel X detX hi)

#print axioms firstGeometricThree
end Q484.Crystal.NeroFirstCopy
