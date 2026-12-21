import Q484.Crystal.ExceptionNeroFirstManyIntegralLift
import Q484.Crystal.ExceptionNeroFirstCechTwoForms
import Q484.Crystal.ExceptionNeroTraceMany
open TensorProduct
namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve Module MulOpposite Q484.CrystalFull Q484.JointCrystal Q484.Spectral Q484.OneEquation
open scoped Classical
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 10000
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ


open Q484.MixedSlots Q484.Height WeierstrassCurve.Affine
theorem firstManyTraceLift (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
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
    (uniform : ∀ l z, vc l ((bet l.1).exp z) =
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
    (τ : F →+* k) (σ : F →+* K) (extend : ∀ a, algebraMap k K (τ a) = σ a)
    {I₁ I₂ J : Type*}
    (Z₀ : WeierstrassCurve.Affine K) [Z₀.IsElliptic]
    (P : PrimitiveCover K Z₀.CoordinateRing (pdInfinityRing Z₀) (pdAffineIntersection Z₀)
      Z₀.CoordinateRing (pdInfinityRing Z₀) (pdAffineIntersection Z₀) I₁ I₂ J)
    (i₀ : I₁) (j₀ : I₂) 
    (h₁ : Z₀.a₁ = 0) (h₂ : Z₀.a₂ = 0) (h₄ : Z₀.a₄ = 0)
    (h : ∀ x y, P.left.pull i₀ (x • KaehlerDifferential.D K Z₀.CoordinateRing y) =
      P.left.f i₀ x • KaehlerDifferential.D K Z₀.CoordinateRing (P.left.f i₀ y))
    (hx : P.left.f i₀ (traceFrobX Z₀) = algebraMap K Z₀.CoordinateRing ((σ w-1)/2) * traceFrobX Z₀)
    (hy : P.left.f i₀ (traceFrobY Z₀) = traceFrobY Z₀)
    (basisMap : (K × K) ≃ₗ[K] H)
    (naturality : ∀ x, (traceTransportBasis Z₀).equiv (basisMap.symm (p (op ζ) (basisMap x))) =
      P.homologyMap i₀ j₀ ((traceTransportBasis Z₀).equiv x))
    (h0 : b 0 = basisMap (1,0)) (h1 : b 1 = basisMap (0,1))
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (T : Fin t.card × Fin 4 → Type) [∀ l, AddCommGroup (T l)] [∀ l, Module k (T l)]
    (f : ∀ l, Basis (Fin 2) k (T l)) (y : ∀ l, H ≃ₗ[K] (K ⊗[k] T l))
    (qmap : ∀ l : Fin t.card × Fin 4, T l →ₗ[k] E (e l.1))
    (matrix : ∀ l, (LinearMap.toMatrix (f l) (d (e l.1)) (qmap l)).transpose =
      ((firstQuotientScale l.2 : F) • A l).map τ)
    (nat : ∀ l z, (qmap l).baseChange K (y l z) = x (e l.1) (p (op (firstQuotientArrow (2*ζ+1) j l.2)) z))
    (fixed : firstFixedWindows (fun l => (LinearMap.toMatrix b ((f l).baseChange K) (y l).toLinearMap).transpose) δ
      (fun l => !![(out l).Λ (1,0),(out l).Λ (0,1);q' l (1,0),q' l (0,1)])
      (threeShiftPeriods ref hli o) A B σ)
    (V : α → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (bB : ∀ i, Basis (Fin 2) k (V i)) (changeBasis : ∀ i, E i ≃ₗ[k] V i)
    (W : α → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (src : ∀ i, W i ≃ₗ[K] (K ⊗[k] V i))
    (red : ∀ i, H ≃ₗ[K] W i)
    (quotNat : ∀ i ∈ t, ∀ z, (changeBasis i).toLinearMap.baseChange K (x i z) = src i (red i z))
    {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    {R₀ : WeierstrassCurve.Affine L} [R₀.IsElliptic] (spec : α → WeierstrassCurve.Affine L) [∀ i, (spec i).IsElliptic]
    (base : (traceEndRing R₀ ⊗[ℤ] ℚ) ≃+ D)
    (π : ∀ i, (spec i).Point →+ R₀.Point) (dual : ∀ i, R₀.Point →+ (spec i).Point)
    [∀ i, Finite (π i).ker] [∀ i, Finite (dual i).ker]
    (hf : ∀ i, TraceRationalMap (π i)) (hg : ∀ i, TraceRationalMap (dual i))
    (n : α → ℕ) (hn : ∀ i, n i ≠ 0)
    (hdual : ∀ i x, dual i (π i x) = n i • x) (hπ : ∀ i y, π i (dual i y) = n i • y)
    (action : ∀ i, traceEndRing (spec i) → Module.End K (W i))
    (scaled : ∀ i ∈ t, ∀ s z, n i • action i s (red i z) =
      red i (p (op (base (tracePush (π i) (dual i) (hf i) (hg i) s ⊗ₜ[ℤ] (1 : ℚ)))) z)) :
    Algebra.trdeg k (periodField k (fun i => Set.range (fun z : ↥(traceEndRing (spec i)) × Fin 2 × Fin 2 =>
      LinearMap.toMatrix ((bB i).baseChange K) ((bB i).baseChange K)
        ((src i).toLinearMap.comp ((action i z.1).comp (src i).symm.toLinearMap)) z.2.1 z.2.2)) t) =
      ((3*t.card : ℕ) : Cardinal) := by
  have hz : (σ w)^2 = -3 := by rw [← map_pow, hw, map_neg, map_ofNat]
  obtain ⟨oneForm,twoForm⟩ := firstCechTwoForms Z₀ P i₀ j₀ (σ w) hz h₁ h₂ h₄ h hx hy
    basisMap p hp ζ naturality b h0 h1
  obtain ⟨index, comm⟩ := traceManyIndex t p red spec base π dual hf hg n hn hdual hπ action scaled
  exact firstManyIntegralLift k dim t e b p hp ζ j hζ hj hs E d x cup alt target pairing w hw δ hd
    ref hli o root hroot hwroot model hΩ₀ bet out q q' u vc compat torsion φ order pullKernel
    orient orient' hΩ hΩ' A B R scale uniform lift zeroEntry G Hout ex ey df per col₀ col₁ source targetExp
    τ σ extend oneForm twoForm flux seed T f y qmap matrix nat fixed
    V bB changeBasis W src red quotNat index action comm

#print axioms firstManyTraceLift
end Q484.Crystal.NeroFirstCopy
