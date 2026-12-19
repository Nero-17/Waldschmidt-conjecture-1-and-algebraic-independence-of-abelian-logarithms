import Q484.Crystal.ExceptionNeroFirstManySameFiber
import Q484.Crystal.ExceptionNeroTracePull
import Q484.Crystal.ExceptionNeroFirstManyTraceLift
import Q484.Crystal.ExceptionNeroFirstManyLiftNative
import Q484.Crystal.ExceptionNeroFirstTowerFamily
open scoped PeriodPair

namespace Q484.Crystal.NeroFirstCopy
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.HeightFull Q484.JointCrystal Q484.MixedSlots
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

set_option maxRecDepth 10000
open WeierstrassCurve.Affine


open TensorProduct Module MulOpposite Q484.CrystalFull Q484.Spectral Q484.OneEquation
set_option maxHeartbeats 7000000
local notation "τΩ" => (2 * Real.pi * Complex.I : ℂ)
open WeierstrassCurve
set_option backward.isDefEq.respectTransparency true
theorem firstManyTowerFiber (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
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
    {L₀ : Type} [Field L₀] [CharZero L₀] [IsAlgClosed L₀] [Algebra F L₀] [DecidableEq L₀] [Algebra L₀ ℂ] [IsScalarTower F L₀ ℂ] {RefE : Fin 3 → WeierstrassCurve.Affine F}
    (ref : ∀ i, CurveBetti (RefE i) L₀)
    (hli : ∀ i, LinearIndependent ℝ ![(ref i).Λ (1,0),(ref i).Λ (0,1)])
    (o : Fin 3)
    (root : ℂ) (hroot : root^2+root+1 = 0) (hwroot : algebraMap F ℂ w = 1+2*root)
    (model : pairCMShortModelN6 ref hli o root)
    (refOrient : 0 < ((ref o).Λ (1,0) / (ref o).Λ (0,1)).im)
    {base : ((Fin t.card) ⊕ ((Fin t.card) × Fin 4)) → AbelianVariety F} {extn : ∀ r, VectorExtension (base r)}
    {emb : ∀ r, (base r).variety.left ⟶ space (Fin 3) F} [∀ r, IsClosedImmersion (emb r)]
    {s : ∀ r i, standardObject (base r) (emb r) i ⟶ (extn r).total}
    {c g₂ : ((Fin t.card) ⊕ ((Fin t.card) × Fin 4)) → F} (g₃ : ((Fin t.card) ⊕ ((Fin t.card) × Fin 4)) → F)
    (data : ∀ r, MarkedArchClassical (extn r) (emb r) (s r) (c r) (g₂ r))
    (reference : ∀ r, CurveBetti (markedShort (g₂ r) (g₃ r)) L₀)
    (proj : ∀ r, ℂ →+ (markedShort (algebraMap F ℂ (g₂ r)) (algebraMap F ℂ (g₃ r))).Point)
    (ker : ∀ r z, proj r z = 0 ↔ ∃ a, (data r).Λ a = z)
    (onto : ∀ r, Function.Surjective (proj r))
    {auxProp : ((Fin t.card) ⊕ ((Fin t.card) × Fin 4)) → Prop} (arch : ∀ r, 0 < ((data r).periods.a / (data r).periods.b).im ∧
      (data r).X = FW.wp (data r).periods ∧
      (∀ z, (data r).S z ≠ 0 → HasDerivAt (data r).ζ (-(data r).X z) z) ∧ auxProp r)
    (u : ∀ l : Fin t.card × Fin 4, Point ((markedShort (g₂ (.inl l.1)) (g₃ (.inl l.1))).baseChange L₀) →+ Point ((markedShort (g₂ (.inr l)) (g₃ (.inr l))).baseChange L₀))
    (vc : ∀ l : Fin t.card × Fin 4, Point (((markedShort (g₂ (.inl l.1)) (g₃ (.inl l.1))).baseChange L₀).baseChange ℂ) →+
      Point (((markedShort (g₂ (.inr l)) (g₃ (.inr l))).baseChange L₀).baseChange ℂ))
    (compat : ∀ l x, complexPointEmbedding (markedShort (g₂ (.inr l)) (g₃ (.inr l))) L₀ (u l x) =
      vc l (complexPointEmbedding (markedShort (g₂ (.inl l.1)) (g₃ (.inl l.1))) L₀ x))
    {k₀ : Type} [Field k₀] [DecidableEq k₀] [CharP k₀ 3] [IsAlgClosed k₀] [Infinite k₀]
    (D₀ : WeierstrassCurve k₀) [D₀.IsElliptic]
    (count : TraceTorsionCount.{0} 3)
    (inclD : traceEndRing D₀.toAffine →+* D)
    (ratEnd : (traceEndRing D₀.toAffine ⊗[ℤ] ℚ) ≃+ D)
    (agree : ∀ r, ratEnd (r ⊗ₜ[ℤ] (1 : ℚ)) = inclD r)
    (z₀ J : traceEndRing D₀.toAffine)
    (cycl : ∀ x, z₀.val (z₀.val x) + z₀.val x + x = 0)
    (twist : ∀ x, J.val (z₀.val x) = z₀.val (z₀.val (J.val x)))
    (jj : ∀ x, J.val (J.val x) = -x)
    (res : ∀ i : Fin t.card, Point ((markedShort (g₂ (.inl i)) (g₃ (.inl i))).baseChange L₀) →+ D₀.toAffine.Point)
    (good : ∀ i, ∃ e : killedBy 4900 (Point ((markedShort (g₂ (.inl i)) (g₃ (.inl i))).baseChange L₀)) ≃+ killedBy 4900 D₀.toAffine.Point,
      ∀ x, (e x).val = res i x.val)
    (L : ∀ l : Fin t.card × Fin 4, AddSubgroup (Point ((markedShort (g₂ (.inl l.1)) (g₃ (.inl l.1))).baseChange L₀)))
    (hL : ∀ l x, x ∈ L l ↔ 4900 • x = 0 ∧ firstPeriodPointMaps J.val (firstPeriodPointW z₀.val) l.2 (res l.1 x) = 0)
    (kernel : ∀ l, (u l).ker = L l)
    (A : Fin t.card × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (uniform : ∀ l z, vc l ((markedTransport (markedComplexCurve (F:=L₀)
        (g₂ (.inl l.1)) (g₃ (.inl l.1)))).symm (proj (.inl l.1) z)) =
      (markedTransport (markedComplexCurve (F:=L₀) (g₂ (.inr l)) (g₃ (.inr l)))).symm
        (proj (.inr l) (algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0)*z)))
    (zeroEntry : ∀ l, A l 0 1 = 0)
    (df : Fin t.card × Fin 4 → (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ))
    (per : ∀ (l : Fin t.card × Fin 4) z, (data (.inl l.1)).expV z = 0 → (data (.inr l)).expV (df l z) = 0)
    (col₀ : ∀ l, df l (1,0) = (algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0),
        algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 1 0)))
    (col₁ : ∀ l, df l (0,1) = (0,algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 1 1)))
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
    (naturality : ∀ x, (traceTransportBasis Z₀).equiv (basisMap.symm (p (op (inclD z₀)) (basisMap x))) =
      P.homologyMap i₀ j₀ ((traceTransportBasis Z₀).equiv x))
    (h0 : b 0 = basisMap (1,0)) (h1 : b 1 = basisMap (0,1))
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (T : Fin t.card × Fin 4 → Type) [∀ l, AddCommGroup (T l)] [∀ l, Module k (T l)]
    (f : ∀ l, Basis (Fin 2) k (T l)) (y : ∀ l, H ≃ₗ[K] (K ⊗[k] T l))
    (qmap : ∀ l : Fin t.card × Fin 4, T l →ₗ[k] E (e l.1))
    (matrix : ∀ l, (LinearMap.toMatrix (f l) (d (e l.1)) (qmap l)).transpose =
      ((firstQuotientScale l.2 : F) • A l).map τ)
    (nat : ∀ l z, (qmap l).baseChange K (y l z) = x (e l.1) (p (op (firstQuotientArrow (2*inclD z₀+1) (inclD J) l.2)) z))
    (fixed : ∀ (R : Fin t.card × Fin 4 → Matrix (Fin 2) (Fin 2) ℤ)
      (B : Fin t.card × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ),
      (∀ l, (R l).map (Int.castRingHom ℚ) = (firstQuotientScale l.2 : ℚ) • B l) →
      (∀ l : Fin t.card × Fin 4, ∀ x y : ℤ, algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0) *
        (data (.inl l.1)).Λ (x,y) = (data (.inr l)).Λ (R l 0 0*x + R l 0 1*y,R l 1 0*x + R l 1 1*y)) →
      firstFixedWindows (fun l => (LinearMap.toMatrix b ((f l).baseChange K) (y l).toLinearMap).transpose) τΩ
      (fun l => !![(data (.inr l)).Λ (1,0),(data (.inr l)).Λ (0,1);(data (.inr l)).quasi (1,0),(data (.inr l)).quasi (0,1)])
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
        pull i a (p (op (inclD r)) z))
    (redNat : ∀ i ∈ t, ∀ z, pull i (π i) z = red i z) :
    Algebra.trdeg k (periodField k (fun i => Set.range (fun z : ↥(traceEndRing (spec i)) × Fin 2 × Fin 2 =>
      LinearMap.toMatrix ((bB i).baseChange K) ((bB i).baseChange K)
        ((src i).toLinearMap.comp ((action i z.1).comp (src i).symm.toLinearMap)) z.2.1 z.2.2)) t) =
      ((3*t.card : ℕ) : Cardinal) := by
  obtain ⟨bet,out,hi,hi',orient,orient',lat,lat',source,targetExp,expon,expon',det,det',_,_⟩ :=
    firstTowerFamily (I := Fin t.card) g₃ data reference proj ker onto arch
  have hd : τΩ ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero
  have hΩ₀ : (threeShiftPeriods ref hli o).det = τΩ := by
    have leg := entry75AnalyticHalf (ref o).exp (ref o).Λ (ref o).hinj (ref o).exactness
      (threeShiftPair ref hli o) (threeShiftPeriods_range ref hli o) refOrient
    rw [Matrix.det_fin_two]
    change (ref o).Λ (1,0) * (2 * tracePeriodZeta (threeShiftPair ref hli o) ((ref o).Λ (0,1) / 2)) -
      (ref o).Λ (0,1) * (2 * tracePeriodZeta (threeShiftPair ref hli o) ((ref o).Λ (1,0) / 2)) = _
    linear_combination 4 * leg
  refine firstManySameFiber (t := t) (F := F) (Y := fun i => markedShort (g₂ (.inl i)) (g₃ (.inl i)))
    (Z := fun l => markedShort (g₂ (.inr l)) (g₃ (.inr l)))
    k dim e b p hp E d x cup alt target pairing w hw τΩ hd
    ref hli o root hroot hwroot model hΩ₀ bet out
    (fun i => (data (.inl i)).quasi) (fun l => (data (.inr l)).quasi)
    u vc compat D₀ count inclD ratEnd agree z₀ J cycl twist jj res good L hL kernel orient orient' det det'
    A ?_ zeroEntry (fun i => (extn (.inl i)).ambientPoints ℂ)
    (fun l => (extn (.inr l)).ambientPoints ℂ)
    (fun i => (data (.inl i)).expV) (fun l => (data (.inr l)).expV)
    df per col₀ col₁ source targetExp τ σ extend Z₀ P i₀ j₀ h₁ h₂ h₄ h hx hy basisMap naturality h0 h1 flux seed T f y qmap matrix nat ?_
    V bB changeBasis W src red quotNat spec π dual hf hg n hn hdual hπ action pull pre post redNat
  · intro l z
    rw [expon,expon']
    exact uniform l z
  · intro R B scale lift
    simp only [lat,lat'] at lift ⊢
    exact fixed R B scale lift

#print axioms firstManyTowerFiber
end Q484.Crystal.NeroFirstCopy

