import Q484.Crystal.ExceptionNeroFirstManyCohomology
import Q484.Crystal.ExceptionNeroFirstManyLiftEquality
namespace Q484.Crystal.NeroFirstCopy
open Module MulOpposite Q484.CrystalFull Q484.JointCrystal Q484.Spectral Q484.OneEquation
open scoped Classical
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 10000
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

open Q484.MixedSlots Q484.Height WeierstrassCurve.Affine
theorem firstManyLiftCohomology (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] {F K α D : Type} [Field F] [NumberField F] [Algebra F ℂ]
    [Field K] [CharZero K] [Algebra k K] [IsScalarTower ℚ k K] [IsAlgClosed K]
    [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] (dim : Module.finrank ℚ D = 4) (N : α → D → Frame K) (t : Finset α) (e : Fin t.card ≃ ↥t)

    {H : Type} [AddCommGroup H] [Module K H] (b : Basis (Fin 2) K H)
    (p : Dᵐᵒᵖ →+* Module.End K H) (hp : Function.Injective p)
    (ζ j : D)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hj : j * ζ = ζ ^ 2 * j) (hs : j ^ 2 = -1)
    (W : α → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (d : ∀ i, Basis (Fin 2) K (W i)) (x : ∀ i, H ≃ₗ[K] W i)
    (entries : ∀ i a, N i a = LinearMap.toMatrix (d i) (d i)
      ((x i).toLinearMap.comp ((p (op a)).comp (x i).symm.toLinearMap)))
    (cup : ∀ i, W i →ₗ[K] W i →ₗ[K] K) (alt : ∀ i z, cup i z z = 0)
    (target : ∀ i, cup i (d i 0) (d i 1) = 1)
    (pairing : ∀ i, cup i (x i (b 0)) (x i (b 1)) = 1)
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
    {D₀ : Type} [AddCommGroup D₀]
    (torsion : ∀ i, killedBy 4900 (Point ((Y i).baseChange L₀)) ≃+ killedBy 4900 D₀)
    (φ : Fin 4 → D₀ →+ D₀)
    (order : ∀ j, Nat.card (φ j).ker = firstDenominator j ^ 2)
    (pullKernel : ∀ (l : Fin t.card × Fin 4) x, u l x = 0 ↔
      ∃ h : 4900 • x = 0, φ l.2 (torsion l.1 ⟨x,h⟩).val = 0)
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
    (zeroEntry : ∀ l, A l 0 1 = 0)
    (G : Fin t.card → Type) (Hout : Fin t.card × Fin 4 → Type)
    [∀ i, AddCommGroup (G i)] [∀ l, AddCommGroup (Hout l)]
    (ex : ∀ i, ℂ × ℂ →+ G i) (ey : ∀ l, ℂ × ℂ →+ Hout l)
    (df : Fin t.card × Fin 4 → (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ))
    (per : ∀ (l : Fin t.card × Fin 4) z, ex l.1 z = 0 → ey l (df l z) = 0)
    (col₀ : ∀ l, df l (1,0) = (algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0),
        algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 1 0)))
    (col₁ : ∀ l, df l (0,1) = (0,algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 1 1)))
    (source : ∀ i v, ex i ((bet i).Λ v,q i v) = 0)
    (targetExp : ∀ l z r, ey l (z,r) = 0 ↔ ∃ v, (out l).Λ v = z ∧ q' l v = r)
    (σ : F →+* K)
    (cl : Polynomial K →ₗ[K] H) (h0 : b 0 = cl 1) (h1 : b 1 = cl (-Polynomial.X))
    (pull : let u := (σ w-1)/2
      ∀ P : Polynomial K, p (op ζ) (cl P) = cl
        (P.comp (Polynomial.C u * Polynomial.X) * Polynomial.derivative (Polynomial.C u * Polynomial.X)))
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (T : Fin t.card × Fin 4 → Type) [∀ l, AddCommGroup (T l)] [∀ l, Module K (T l)]
    (f : ∀ l, Basis (Fin 2) K (T l)) (y : ∀ l, H ≃ₗ[K] T l)
    (qmap : ∀ l : Fin t.card × Fin 4, T l →ₗ[K] W (e l.1))
    (matrix : ∀ l, (LinearMap.toMatrix (f l) (d (e l.1)) (qmap l)).transpose =
      ((firstQuotientScale l.2 : F) • A l).map σ)
    (nat : ∀ l z, qmap l (y l z) = x (e l.1) (p (op (firstQuotientArrow (2*ζ+1) j l.2)) z))
    (fixed : firstFixedWindows (fun l => (LinearMap.toMatrix b (f l) (y l).toLinearMap).transpose) δ
      (fun l => !![(out l).Λ (1,0),(out l).Λ (0,1);q' l (1,0),q' l (0,1)])
      (threeShiftPeriods ref hli o) A B σ) :
    Algebra.trdeg k (periodField k (endoEntries N) t) = ((3*t.card : ℕ) : Cardinal) := by
  have sq : (σ w)^2 = -3 := by rw [← map_pow,hw,map_neg,map_ofNat]
  obtain ⟨ρ,_,rows,diag⟩ := firstCrystalDiag b p hp ζ (σ w) sq cl h0 h1 pull
  let U := fun i => (LinearMap.toMatrix b (d i) (x i).toLinearMap).transpose
  have h (i : α) := firstRowAtLift b p (d i) (x i) (cup i) (alt i) (target i) (pairing i)
  rw [← firstColumnsField N]
  refine firstManyLiftEquality k dim _ t e ρ ζ j U hζ hj hs (fun i => (h i).1) ?_ w hw δ hd
    ref hli o root hroot hwroot model hΩ₀ bet out q q' u v compat torsion φ order pullKernel
    orient orient' hΩ hΩ' A B R scale uniform lift zeroEntry G Hout ex ey df per col₀ col₁ source targetExp
    σ diag flux seed _ ?_ fixed
  · intro i a
    rw [entries,rows]
    exact (h i).2 a
  · intro l
    rw [← matrix,rows]
    exact firstRowArrow b (d (e l.1)) (f l) (x (e l.1)) (y l) (qmap l) _ (nat l)

#print axioms firstManyLiftCohomology
end Q484.Crystal.NeroFirstCopy
