import Q484.Crystal.ExceptionNeroFirstManyLiftNative
import Q484.Crystal.ExceptionNeroFirstManyTraceLift
import Q484.Crystal.ExceptionNeroFirstSameArrows
import Q484.Crystal.ExceptionNeroTracePull
open TensorProduct
namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve Module MulOpposite Q484.CrystalFull Q484.JointCrystal Q484.Spectral Q484.OneEquation
open scoped Classical
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 10000
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ


open Q484.MixedSlots Q484.Height WeierstrassCurve.Affine
theorem firstManySameFiber (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] {F K α D : Type} [Field F] [NumberField F] [Algebra F ℂ]
    [Field K] [CharZero K] [Algebra k K] [IsScalarTower ℚ k K] [IsAlgClosed K]
    [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] (dim : Module.finrank ℚ D = 4) (t : Finset α) (e : Fin t.card ≃ ↥t)

    {H : Type} [AddCommGroup H] [Module K H] (b : Basis (Fin 2) K H)
    (p : Dᵐᵒᵖ →+* Module.End K H) (hp : Function.Injective p)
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
    {k₀ : Type} [Field k₀] [DecidableEq k₀] [CharP k₀ 3] [IsAlgClosed k₀] [Infinite k₀]
    (D₀ : WeierstrassCurve k₀) [D₀.IsElliptic]
    (count : TraceTorsionCount.{0} 3)
    (ι : traceEndRing D₀.toAffine →+* D)
    (base : (traceEndRing D₀.toAffine ⊗[ℤ] ℚ) ≃+ D)
    (agree : ∀ r, base (r ⊗ₜ[ℤ] (1 : ℚ)) = ι r)
    (z₀ J : traceEndRing D₀.toAffine)
    (cycl : ∀ x, z₀.val (z₀.val x) + z₀.val x + x = 0)
    (twist : ∀ x, J.val (z₀.val x) = z₀.val (z₀.val (J.val x)))
    (jj : ∀ x, J.val (J.val x) = -x)
    (res : ∀ i, Point ((Y i).baseChange L₀) →+ D₀.toAffine.Point)
    (good : ∀ i, ∃ e : killedBy 4900 (Point ((Y i).baseChange L₀)) ≃+ killedBy 4900 D₀.toAffine.Point,
      ∀ x, (e x).val = res i x.val)
    (L : ∀ l : Fin t.card × Fin 4, AddSubgroup (Point ((Y l.1).baseChange L₀)))
    (hL : ∀ l x, x ∈ L l ↔ 4900 • x = 0 ∧ firstPeriodPointMaps J.val (firstPeriodPointW z₀.val) l.2 (res l.1 x) = 0)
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
    {I₁ I₂ J₀ : Type*}
    (Z₀ : WeierstrassCurve.Affine K) [Z₀.IsElliptic]
    (P : PrimitiveCover K Z₀.CoordinateRing (pdInfinityRing Z₀) (pdAffineIntersection Z₀)
      Z₀.CoordinateRing (pdInfinityRing Z₀) (pdAffineIntersection Z₀) I₁ I₂ J₀)
    (i₀ : I₁) (j₀ : I₂) 
    (h₁ : Z₀.a₁ = 0) (h₂ : Z₀.a₂ = 0) (h₄ : Z₀.a₄ = 0)
    (h : ∀ x y, P.left.pull i₀ (x • KaehlerDifferential.D K Z₀.CoordinateRing y) =
      P.left.f i₀ x • KaehlerDifferential.D K Z₀.CoordinateRing (P.left.f i₀ y))
    (hx : P.left.f i₀ (traceFrobX Z₀) = algebraMap K Z₀.CoordinateRing ((σ w-1)/2) * traceFrobX Z₀)
    (hy : P.left.f i₀ (traceFrobY Z₀) = traceFrobY Z₀)
    (basisMap : (K × K) ≃ₗ[K] H)
    (naturality : ∀ x, (traceTransportBasis Z₀).equiv (basisMap.symm (p (op (ι z₀)) (basisMap x))) =
      P.homologyMap i₀ j₀ ((traceTransportBasis Z₀).equiv x))
    (h0 : b 0 = basisMap (1,0)) (h1 : b 1 = basisMap (0,1))
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (T : Fin t.card × Fin 4 → Type) [∀ l, AddCommGroup (T l)] [∀ l, Module k (T l)]
    (f : ∀ l, Basis (Fin 2) k (T l)) (y : ∀ l, H ≃ₗ[K] (K ⊗[k] T l))
    (qmap : ∀ l : Fin t.card × Fin 4, T l →ₗ[k] E (e l.1))
    (matrix : ∀ l, (LinearMap.toMatrix (f l) (d (e l.1)) (qmap l)).transpose =
      ((firstQuotientScale l.2 : F) • A l).map τ)
    (nat : ∀ l z, (qmap l).baseChange K (y l z) = x (e l.1) (p (op (firstQuotientArrow (2*ι z₀+1) (ι J) l.2)) z))
    (fixed : ∀ (R : Fin t.card × Fin 4 → Matrix (Fin 2) (Fin 2) ℤ)
      (B : Fin t.card × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ),
      (∀ l, (R l).map (Int.castRingHom ℚ) = (firstQuotientScale l.2 : ℚ) • B l) →
      (∀ l : Fin t.card × Fin 4, ∀ x y : ℤ, algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0) *
        (bet l.1).Λ (x,y) = (out l).Λ (R l 0 0*x + R l 0 1*y,R l 1 0*x + R l 1 1*y)) →
      firstFixedWindows (fun l => (LinearMap.toMatrix b ((f l).baseChange K) (y l).toLinearMap).transpose) δ
      (fun l => !![(out l).Λ (1,0),(out l).Λ (0,1);q' l (1,0),q' l (0,1)])
      (threeShiftPeriods ref hli o) A B σ)
    (V : α → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (bB : ∀ i, Basis (Fin 2) k (V i)) (changeBasis : ∀ i, E i ≃ₗ[k] V i)
    (W : α → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (src : ∀ i, W i ≃ₗ[K] (K ⊗[k] V i))
    (red : ∀ i, H ≃ₗ[K] W i)
    (quotNat : ∀ i ∈ t, ∀ z, (changeBasis i).toLinearMap.baseChange K (x i z) = src i (red i z))
    (spec : α → WeierstrassCurve.Affine k₀) [∀ i, (spec i).IsElliptic]
    (π : ∀ i, (spec i).Point →+ D₀.toAffine.Point) (dual : ∀ i, D₀.toAffine.Point →+ (spec i).Point)
    [∀ i, Finite (π i).ker] [∀ i, Finite (dual i).ker]
    (hf : ∀ i, TraceRationalMap (π i)) (hg : ∀ i, TraceRationalMap (dual i))
    (n : α → ℕ) (hn : ∀ i, n i ≠ 0)
    (hdual : ∀ i x, dual i (π i x) = n i • x) (hπ : ∀ i y, π i (dual i y) = n i • y)
    (action : ∀ i, traceEndRing (spec i) →+ Module.End K (W i))
    (pull : ∀ i, ((spec i).Point →+ D₀.toAffine.Point) → H →ₗ[K] W i)
    (pre : ∀ i ∈ t, ∀ (s : traceEndRing (spec i)) (a : (spec i).Point →+ D₀.toAffine.Point),
      TraceRationalMap a → ∀ z, pull i (a.comp s.val) z = action i s (pull i a z))
    (post : ∀ i ∈ t, ∀ (r : traceEndRing D₀.toAffine) (a : (spec i).Point →+ D₀.toAffine.Point),
      TraceRationalMap a → ∀ z, pull i (r.val.comp a) z =
        pull i a (p (op (ι r)) z))
    (redNat : ∀ i ∈ t, ∀ z, pull i (π i) z = red i z) :
    Algebra.trdeg k (periodField k (fun i => Set.range (fun z : ↥(traceEndRing (spec i)) × Fin 2 × Fin 2 =>
      LinearMap.toMatrix ((bB i).baseChange K) ((bB i).baseChange K)
        ((src i).toLinearMap.comp ((action i z.1).comp (src i).symm.toLinearMap)) z.2.1 z.2.2)) t) =
      ((3*t.card : ℕ) : Cardinal) := by
  have hz : (σ w)^2 = -3 := by rw [← map_pow, hw, map_neg, map_ofNat]
  obtain ⟨oneForm,twoForm⟩ := firstCechTwoForms Z₀ P i₀ j₀ (σ w) hz h₁ h₂ h₄ h hx hy
    basisMap p hp (ι z₀) naturality b h0 h1
  obtain ⟨hζ,hj,hs⟩ := firstSameArrows ι z₀ J cycl twist jj
  obtain ⟨index,comm⟩ := traceManyPull t p red spec base π dual hf hg n hn hdual hπ action pull pre
    (by intro i hi r a ha z; rw [agree]; exact post i hi r a ha z) redNat
  rw [firstEndoTransport k t p V bB W src red
    (fun i (s : traceEndRing (spec i)) => index i (s ⊗ₜ[ℤ] (1 : ℚ)))
    (fun i => firstTensorDen (index i)) (fun i s => action i s) comm]
  obtain ⟨cl,hcl0,hcl1,hpull⟩ := firstTwoForms b (p (op (ι z₀))) ((σ w-1)/2) oneForm twoForm
  exact firstManyLiftNative k dim t e b p hp (ι z₀) (ι J) hζ hj hs E d x cup alt target pairing w hw δ hd
    ref hli o root hroot hwroot model hΩ₀ bet out q q' u vc compat D₀ count z₀.val J.val cycl twist jj
    res good L hL kernel orient orient' hΩ hΩ' A uniform zeroEntry G Hout ex ey df per col₀ col₁ source targetExp
    τ σ extend cl hcl0 hcl1 hpull flux seed T f y qmap matrix nat fixed
    (fun i a => firstOriginalEntries (bB i) (src i) (firstRedEnd p (red i)) a)
    (fun _ => Equiv.refl D) V bB changeBasis W src (fun i d => firstRedEnd p (red i) (op d))
    (fun i => (red i).toLinearMap) (fun _ _ => rfl) quotNat
    (fun i _ a z => firstRedEnd_comm p (red i) a z)

#print axioms firstManySameFiber
end Q484.Crystal.NeroFirstCopy
