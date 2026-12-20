import Q484.Crystal.ExceptionNeroFirstManyLiftAlgebraic
import Q484.MixedSlots.FirstPeriodKernelInput
import Q484.Crystal.ExceptionNeroFirstPeriodScaledInput
import Q484.Crystal.ExceptionNeroFirstManyAlgebraic
open TensorProduct
namespace Q484.Crystal.NeroFirstCopy
open Module MulOpposite Q484.CrystalFull Q484.JointCrystal Q484.Spectral Q484.OneEquation
open scoped Classical
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 10000
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ


open Q484.MixedSlots Q484.Height WeierstrassCurve.Affine
theorem firstManyLiftNative (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] {F K α D : Type} [Field F] [NumberField F] [Algebra F ℂ]
    [Field K] [CharZero K] [Algebra k K] [IsScalarTower ℚ k K] [IsAlgClosed K]
    [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] (dim : Module.finrank ℚ D = 4) (t : Finset α) (e : Fin t.card ≃ ↥t)

    {H : Type} [AddCommGroup H] [Module K H] (b : Basis (Fin 2) K H)
    (p : Dᵐᵒᵖ →+* Module.End K H) (hp : Function.Injective p)
    (ζ j : D)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hj : j * ζ = ζ ^ 2 * j) (hs : j ^ 2 = -1)
    (E : α → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]
    (d : ∀ i, Basis (Fin 2) k (E i)) (x : ∀ i, H ≃ₗ[K] (K ⊗[k] E i))
    (cup : ∀ i, (K ⊗[k] E i) →ₗ[K] (K ⊗[k] E i) →ₗ[K] K) (alt : ∀ i z, cup i z z = 0)
    (target : ∀ i, cup i ((d i).baseChange K 0) ((d i).baseChange K 1) = 1)
    (pairing : ∀ i, cup i (x i (b 0)) (x i (b 1)) = 1)
    (w : F) (hw : w^2 = -3)
    (δ : ℂ) (hd : δ ≠ 0)
    {L₀ : Type} [Field L₀] [Algebra F L₀] [DecidableEq L₀] [Algebra L₀ ℂ] [IsScalarTower F L₀ ℂ] {RefE : Fin 3 → WeierstrassCurve.Affine F}
    (ref : ∀ i, CurveBetti (RefE i) L₀)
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
    (vc : ∀ l : Fin t.card × Fin 4, Point (((Y l.1).baseChange L₀).baseChange ℂ) →+
      Point (((Z l).baseChange L₀).baseChange ℂ))
    (compat : ∀ l x, complexPointEmbedding (Z l) L₀ (u l x) =
      vc l (complexPointEmbedding (Y l.1) L₀ x))
    {k₀ : Type} [Field k₀] [DecidableEq k₀] [CharP k₀ 3] [IsSepClosed k₀]
    (D₀ : WeierstrassCurve k₀) [D₀.IsElliptic]
    (count : TraceTorsionCount.{0} 3)
    (z₀ J : D₀.toAffine.Point →+ D₀.toAffine.Point)
    (cycl : ∀ x, z₀ (z₀ x) + z₀ x + x = 0)
    (twist : ∀ x, J (z₀ x) = z₀ (z₀ (J x)))
    (jj : ∀ x, J (J x) = -x)
    (res : ∀ i, Point ((Y i).baseChange L₀) →+ D₀.toAffine.Point)
    (good : ∀ i, ∃ e : killedBy 4900 (Point ((Y i).baseChange L₀)) ≃+ killedBy 4900 D₀.toAffine.Point,
      ∀ x, (e x).val = res i x.val)
    (L : ∀ l : Fin t.card × Fin 4, AddSubgroup (Point ((Y l.1).baseChange L₀)))
    (hL : ∀ l x, x ∈ L l ↔ 4900 • x = 0 ∧ firstPeriodPointMaps J (firstPeriodPointW z₀) l.2 (res l.1 x) = 0)
    (kernel : ∀ l, (u l).ker = L l)
    (orient : ∀ i, 0 < ((bet i).Λ (1,0) / (bet i).Λ (0,1)).im)
    (orient' : ∀ l, 0 < ((out l).Λ (1,0) / (out l).Λ (0,1)).im)
    (hΩ : ∀ i, (!![(bet i).Λ (1,0),(bet i).Λ (0,1);q i (1,0),q i (0,1)] : M₂).det = δ)
    (hΩ' : ∀ l, (!![(out l).Λ (1,0),(out l).Λ (0,1);q' l (1,0),q' l (0,1)] : M₂).det = δ)
    (A : Fin t.card × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (uniform : ∀ l z, vc l ((bet l.1).exp z) =
      (out l).exp (algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0)*z))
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
    (τ : F →+* k) (σ : F →+* K) (extend : ∀ a, algebraMap k K (τ a) = σ a)
    (cl : Polynomial K →ₗ[K] H) (h0 : b 0 = cl 1) (h1 : b 1 = cl (-Polynomial.X))
    (pull : let u := (σ w-1)/2
      ∀ P : Polynomial K, p (op ζ) (cl P) = cl
        (P.comp (Polynomial.C u * Polynomial.X) * Polynomial.derivative (Polynomial.C u * Polynomial.X)))
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (T : Fin t.card × Fin 4 → Type) [∀ l, AddCommGroup (T l)] [∀ l, Module k (T l)]
    (f : ∀ l, Basis (Fin 2) k (T l)) (y : ∀ l, H ≃ₗ[K] (K ⊗[k] T l))
    (qmap : ∀ l : Fin t.card × Fin 4, T l →ₗ[k] E (e l.1))
    (matrix : ∀ l, (LinearMap.toMatrix (f l) (d (e l.1)) (qmap l)).transpose =
      ((firstQuotientScale l.2 : F) • A l).map τ)
    (nat : ∀ l z, (qmap l).baseChange K (y l z) = x (e l.1) (p (op (firstQuotientArrow (2*ζ+1) j l.2)) z))
    (fixed : ∀ (R : Fin t.card × Fin 4 → Matrix (Fin 2) (Fin 2) ℤ)
      (B : Fin t.card × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ),
      (∀ l, (R l).map (Int.castRingHom ℚ) = (firstQuotientScale l.2 : ℚ) • B l) →
      (∀ l : Fin t.card × Fin 4, ∀ x y : ℤ, algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0) *
        (bet l.1).Λ (x,y) = (out l).Λ (R l 0 0*x + R l 0 1*y,R l 1 0*x + R l 1 1*y)) →
      firstFixedWindows (fun l => (LinearMap.toMatrix b ((f l).baseChange K) (y l).toLinearMap).transpose) δ
      (fun l => !![(out l).Λ (1,0),(out l).Λ (0,1);q' l (1,0),q' l (0,1)])
      (threeShiftPeriods ref hli o) A B σ)
    {κ : Type} (N : α → κ → Frame K) (index : α → κ ≃ D)
    (V : α → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (bB : ∀ i, Basis (Fin 2) k (V i)) (changeBasis : ∀ i, E i ≃ₗ[k] V i)
    (W : α → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (src : ∀ i, W i ≃ₗ[K] (K ⊗[k] V i))
    (v : ∀ i, κ → Module.End K (W i)) (red : ∀ i, H →ₗ[K] W i)
    (rN : ∀ i d, N i d = LinearMap.toMatrix ((bB i).baseChange K) ((bB i).baseChange K)
      ((src i).toLinearMap.comp ((v i d).comp (src i).symm.toLinearMap)))
    (quotNat : ∀ i ∈ t, ∀ z, (changeBasis i).toLinearMap.baseChange K (x i z) = src i (red i z))
    (comm : ∀ i ∈ t, ∀ d z, v i d (red i z) = red i (p (op (index i d)) z)) :
    Algebra.trdeg k (periodField k (endoEntries N) t) = ((3*t.card : ℕ) : Cardinal) := by
  obtain ⟨ww,anti⟩ := firstPeriodPointRelations z₀ J cycl twist
  have order := firstPeriodLocalOrder J (firstPeriodPointW z₀) jj ww anti
    (count _ D₀ 25 (by decide) (by decide))
    (count _ D₀ 196 (by decide) (by decide))
    (count _ D₀ (25^2) (by decide) (by decide))
    (count _ D₀ (196^2) (by decide) (by decide))
  choose torsion he using good
  have pulled := firstPeriodKernelInput (firstPeriodPointMaps J (firstPeriodPointW z₀))
    res torsion he L hL u kernel
  obtain ⟨R,B,scale,lift⟩ := firstPeriodScaledInput bet out vc A uniform
  exact firstManyLiftAlgebraic k dim t e b p hp ζ j hζ hj hs E d x cup alt target pairing w hw δ hd
    ref hli o root hroot hwroot model hΩ₀ bet out q q' u vc compat torsion
    (firstPeriodPointMaps J (firstPeriodPointW z₀)) order pulled orient orient' hΩ hΩ'
    A B R scale uniform lift zeroEntry G Hout ex ey df per col₀ col₁ source targetExp
    τ σ extend cl h0 h1 pull flux seed T f y qmap matrix nat (fixed R B scale lift)
    N index V bB changeBasis W src v red rN quotNat comm
#print axioms firstManyLiftNative
end Q484.Crystal.NeroFirstCopy
