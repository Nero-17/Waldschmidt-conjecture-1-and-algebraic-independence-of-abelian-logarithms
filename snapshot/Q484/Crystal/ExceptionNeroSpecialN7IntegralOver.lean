import Q484.Crystal.ExceptionNeroSpecialN7IntegralCM
import Q484.Crystal.ExceptionNeroSpecialN7Over
open CategoryTheory.MonoidalCategory
open IsLocalRing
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
theorem firstManyIntegralCMOver (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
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
    (BV : ValuationSubring L₀) [DecidableEq (ResidueField BV)] [CharP (ResidueField BV) 3]
    [IsAlgClosed (ResidueField BV)] [Infinite (ResidueField BV)]
    (D₀ : WeierstrassCurve (ResidueField BV)) [D₀.IsElliptic]
    (count : TraceTorsionCount.{0} 3)
    (inclD : traceEndRing D₀.toAffine →+* D)
    (ratEnd : (traceEndRing D₀.toAffine ⊗[ℤ] ℚ) ≃+ D)
    (agree : ∀ r, ratEnd (r ⊗ₜ[ℤ] (1 : ℚ)) = inclD r)
    (hD₀ : D₀ = ⟨0,0,0,-1,0⟩) (unitI : ResidueField BV) (hunitI : unitI^2 = -1)
    (integral : Fin t.card ⊕ (Fin t.card × Fin 4) → WeierstrassCurve BV)
    (generic : Fin t.card ⊕ (Fin t.card × Fin 4) → WeierstrassCurve L₀)
    [∀ i, (generic i).IsElliptic]
    (special : Fin t.card ⊕ (Fin t.card × Fin 4) → WeierstrassCurve (ResidueField BV))
    [∀ i, (special i).IsElliptic]
    (hgeneric : ∀ i, (integral i).map BV.toSubring.subtype = generic i)
    (hspec : ∀ i, (integral i).map (residue BV) = special i)
    (countGen : TraceTorsionCount.{0} (ringChar L₀))
    (ga : ∀ i, Point ((markedShort (g₂ i) (g₃ i)).baseChange L₀) ≃+ (generic i).toAffine.Point)
    (spec : α → WeierstrassCurve (ResidueField BV)) [∀ i, (spec i).IsElliptic]
    (ss : ∀ i (P : (spec i).toAffine.Point), (3 : ℕ) • P = 0 → P = 0)
    (same : ∀ i, special (.inl i) = spec (e i).val)
    (targetMark : ∀ l, (special (.inr l)).toAffine.Point ≃+ D₀.toAffine.Point)
    (dualC : ∀ l : Fin t.card × Fin 4, Point (((markedShort (g₂ (.inr l)) (g₃ (.inr l))).baseChange L₀).baseChange ℂ) →+
      Point (((markedShort (g₂ (.inl l.1)) (g₃ (.inl l.1))).baseChange L₀).baseChange ℂ))
    (degree : ∀ l z, dualC l (vc l z) = firstDenominator l.2 ^ 2 • z)
    (mark : ∀ r : ∀ i, (generic i).toAffine.Point →+ (special i).toAffine.Point,
      (∀ i, TracePointResidue (B := ↥BV) BV.toSubring.subtype (residue BV) (generic i) (special i) (r i)) →
      ∀ l z, targetMark l (r (.inr l) (ga (.inr l) (u l z))) =
        firstPeriodPointMaps (specialN7JEnd D₀ hD₀ unitI hunitI).val (firstPeriodPointW (specialN7ZetaEnd D₀ hD₀).val) l.2 (((specialN7Identify (same l.1)).trans (specialN7Pick spec D₀ hD₀ ss (e l.1).val)) (r (.inl l.1) (ga (.inl l.1) z))))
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
    (ζ₀ scaleCM : K) (hz : ζ₀^2 + ζ₀ + 1 = 0) (hu : scaleCM^2 = ζ₀ - 1)
    (hwσ : σ w = 1 + 2 * ζ₀^2)
    [(firstCMCurve ζ₀).IsElliptic]
    (P : PrimitiveCover K (firstCMCurve ζ₀).CoordinateRing (pdInfinityRing (firstCMCurve ζ₀)) (pdAffineIntersection (firstCMCurve ζ₀))
      (firstCMCurve ζ₀).CoordinateRing (pdInfinityRing (firstCMCurve ζ₀)) (pdAffineIntersection (firstCMCurve ζ₀)) I₁ I₂ J₀)
    (i₀ : I₁) (j₀ : I₂) 
    (h : ∀ x y, P.left.pull i₀ (x • KaehlerDifferential.D K (firstCMCurve ζ₀).CoordinateRing y) =
      P.left.f i₀ x • KaehlerDifferential.D K (firstCMCurve ζ₀).CoordinateRing (P.left.f i₀ y))
    (hx : P.left.f i₀ (traceFrobX (firstCMCurve ζ₀)) = algebraMap K (firstCMCurve ζ₀).CoordinateRing (ζ₀^2) * (traceFrobX (firstCMCurve ζ₀) + 1))
    (hy : P.left.f i₀ (traceFrobY (firstCMCurve ζ₀)) = traceFrobY (firstCMCurve ζ₀))
    (basisMap : (K × K) ≃ₗ[K] H)
    (naturality : ∀ x, (traceTransportBasis (firstCMCurve ζ₀)).equiv (basisMap.symm (p (op (inclD (specialN7ZetaEnd D₀ hD₀))) (basisMap x))) =
      P.homologyMap i₀ j₀ ((traceTransportBasis (firstCMCurve ζ₀)).equiv x))
    (h0 : b 0 = scaleCM⁻¹ • basisMap (1,0))
    (h1 : b 1 = scaleCM⁻¹ • basisMap (1,0) + scaleCM • basisMap (0,1))
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (T : Fin t.card × Fin 4 → Type) [∀ l, AddCommGroup (T l)] [∀ l, Module k (T l)]
    (f : ∀ l, Basis (Fin 2) k (T l)) (y : ∀ l, H ≃ₗ[K] (K ⊗[k] T l))
    (qmap : ∀ l : Fin t.card × Fin 4, T l →ₗ[k] E (e l.1))
    (matrix : ∀ l, (LinearMap.toMatrix (f l) (d (e l.1)) (qmap l)).transpose =
      ((firstQuotientScale l.2 : F) • A l).map τ)
    (nat : ∀ l z, (qmap l).baseChange K (y l z) = x (e l.1) (p (op (firstQuotientArrow (2*inclD (specialN7ZetaEnd D₀ hD₀)+1) (inclD (specialN7JEnd D₀ hD₀ unitI hunitI)) l.2)) z))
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
    (action : ∀ i, traceEndRing (spec i).toAffine →+ Module.End K (W i))
    (X : α → Over (Spec (.of (ResidueField BV)))) (Y : Over (Spec (.of (ResidueField BV))))
    [∀ i, IsReduced (X i).left] [∀ i, LocallyOfFiniteType (X i).hom]
    [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    (phi : ∀ i, X i ⟶ Y)
    (xpt : ∀ i, (𝟙_ (Over (Spec (.of (ResidueField BV)))) ⟶ X i) → (spec i).toAffine.Point)
    (ypt : (𝟙_ (Over (Spec (.of (ResidueField BV)))) ⟶ Y) ≃ D₀.toAffine.Point)
    (hphi : ∀ i ∈ t, ∀ P, ypt (P ≫ phi i) = specialN7Pick spec D₀ hD₀ ss i (xpt i P))
    (read : ∀ i, (X i ⟶ Y) → H →ₗ[K] W i)
    (cols : ∀ i ∈ t, ∀ j, src i (read i (phi i) (b j)) =
      (changeBasis i).toLinearMap.baseChange K (x i (b j)))
    (charts : ∀ i ∈ t, ∀ s : traceEndRing (spec i).toAffine,
      ∀ r : traceEndRing D₀.toAffine,
      (∀ P, r.val P = specialN7Pick spec D₀ hD₀ ss i
        (s.val ((specialN7Pick spec D₀ hD₀ ss i).symm P))) →
      ∃ (a : X i ⟶ X i) (c : Y ⟶ Y),
        (∀ P, xpt i (P ≫ a) = s.val (xpt i P)) ∧
        (∀ P, ypt (P ≫ c) = r.val (ypt P)) ∧
        (∀ j, read i (a ≫ phi i) (b j) = action i s (read i (phi i) (b j))) ∧
        (∀ j, read i (phi i ≫ c) (b j) = read i (phi i) (p (op (inclD r)) (b j)))) :
    Algebra.trdeg k (periodField k (fun i => Set.range (fun z : ↥(traceEndRing (spec i).toAffine) × Fin 2 × Fin 2 =>
      LinearMap.toMatrix ((bB i).baseChange K) ((bB i).baseChange K)
        ((src i).toLinearMap.comp ((action i z.1).comp (src i).symm.toLinearMap)) z.2.1 z.2.2)) t) =
      ((3*t.card : ℕ) : Cardinal) := by
  let bSpec := specialN7Pick spec D₀ hD₀ ss
  let sb : ∀ i, (special i).toAffine.Point ≃+ D₀.toAffine.Point
    | .inl i => (specialN7Identify (same i)).trans (bSpec (e i).val)
    | .inr l => targetMark l
  let π := fun i => (bSpec i).toAddMonoidHom
  let dual := fun i => (bSpec i).symm.toAddMonoidHom
  letI : ∀ i, Finite (π i).ker := fun i => (specialN7UnitDegree (bSpec i)).1
  letI : ∀ i, Finite (dual i).ker := fun i => (specialN7UnitDegree (bSpec i)).2.1
  obtain ⟨cycl,twist,jj,_,_⟩ := specialN7Canonical D₀ hD₀ unitI hunitI
  let z₀ := specialN7ZetaEnd D₀ hD₀
  let jEnd := specialN7JEnd D₀ hD₀ unitI hunitI
  obtain ⟨hζ,hj,hs⟩ := firstSameArrows inclD z₀ jEnd cycl twist jj
  obtain ⟨oneForm,twoForm⟩ := firstCMCurveActual ζ₀ scaleCM hz hu P i₀ j₀ h hx hy
    basisMap (p (op (inclD z₀))) naturality
  rw [← h0] at oneForm
  rw [← h1] at twoForm
  have hrootK : (σ w-1)/2 = ζ₀^2 := by rw [hwσ]; ring
  rw [← hrootK] at oneForm twoForm
  have hf : ∀ i, TraceRationalMap (π i) := fun i => (specialN7PickRat spec D₀ hD₀ ss i).1
  have hg : ∀ i, TraceRationalMap (dual i) := fun i => (specialN7PickRat spec D₀ hD₀ ss i).2
  obtain ⟨index,comm⟩ := traceManyUnitOver t p red (fun i => (spec i).toAffine)
    ratEnd π dual hf hg action (fun i => (bSpec i).symm_apply_apply)
    (fun i => (bSpec i).apply_symm_apply) X Y phi xpt ypt hphi read b
    (fun i hi j => (src i).injective ((cols i hi j).trans (quotNat i hi (b j))))
    (by
      intro i hi s
      rw [agree]
      exact charts i hi s (tracePush (π i) (dual i) (hf i) (hg i) s) (fun _ => rfl))
  rw [firstEndoTransport k t p V bB W src red
    (fun i (s : traceEndRing (spec i).toAffine) => index i (s ⊗ₜ[ℤ] (1 : ℚ)))
    (fun i => firstTensorDen (index i)) (fun i s => action i s) comm]
  obtain ⟨cl,hcl0,hcl1,hpull⟩ := firstTwoForms b (p (op (inclD z₀))) ((σ w-1)/2) oneForm twoForm
  exact firstManyTowerMarked (F := F) (t := t) (g₂ := g₂) (base := base)
    (extn := extn) (emb := emb) (s := s) (c := c) (P := auxProp)
    k dim e b p hp (inclD z₀) (inclD jEnd) hζ hj hs E d x cup alt target pairing w hw
    ref hli o root hroot hwroot model refOrient g₃ data reference proj ker onto arch
    u vc compat D₀ count z₀.val jEnd.val cycl twist jj BV integral generic special hgeneric hspec
    countGen ga sb dualC degree mark A uniform zeroEntry df per col₀ col₁ τ σ extend
    cl hcl0 hcl1 hpull flux seed T f y qmap matrix nat fixed
    (fun i a => firstOriginalEntries (bB i) (src i) (firstRedEnd p (red i)) a)
    (fun _ => Equiv.refl D) V bB changeBasis W src (fun i d => firstRedEnd p (red i) (op d))
    (fun i => (red i).toLinearMap) (fun _ _ => rfl) quotNat
    (fun i _ a z => firstRedEnd_comm p (red i) a z)

#print axioms firstManyIntegralCMOver
end Q484.Crystal.NeroFirstCopy
