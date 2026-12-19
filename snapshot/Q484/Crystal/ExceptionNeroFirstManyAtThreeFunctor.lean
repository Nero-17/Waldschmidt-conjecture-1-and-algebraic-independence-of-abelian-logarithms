import Q484.Crystal.ExceptionNeroFirstManyAtThreeMarked
import Q484.Crystal.ExceptionNeroSpecialN7IntegralFunctor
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
theorem firstScaleFromBase {F k K : Type} [Field F] [Field k] [IsAlgClosed k]
    [Field K] [Algebra k K] (τ : F →+* k) (σ : F →+* K)
    (extend : ∀ a, algebraMap k K (τ a) = σ a) (w : F) :
    ∃ u : k, (algebraMap k K u)^2 = σ ((-w-1)/2) - 1 := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (τ ((-w-1)/2) - 1) (by decide : 0 < (2 : ℕ))
  exact ⟨u, by rw [← map_pow, hu, map_sub, map_one, extend]⟩

theorem firstManyAtThreeFunctor (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] {F K α D : Type} [Field F] [NumberField F] [Algebra F ℂ]
    [Field K] [CharZero K] [Algebra k K] [IsScalarTower ℚ k K] [IsAlgClosed K]
    [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] (dim : Module.finrank ℚ D = 4) (t : Finset α) (e : Fin t.card ≃ ↥t)

    {H : Type} [AddCommGroup H] [Module K H]
    (p : Dᵐᵒᵖ →+* Module.End K H) (hp : Function.Injective p)
    (E : α → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]
    (d : ∀ i, Basis (Fin 2) k (E i)) (x : ∀ i, H ≃ₗ[K] (K ⊗[k] E i))
    (cup : ∀ i, (K ⊗[k] E i) →ₗ[K] (K ⊗[k] E i) →ₗ[K] K) (alt : ∀ i z, cup i z z = 0)
    (target : ∀ i, cup i ((d i).baseChange K 0) ((d i).baseChange K 1) = 1)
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
    (completion : n6SpectralExtension {T | T.ordinary} n6CompleteTargets)
    (extension : n7PositiveExtension)
    (boundary : n6PricedBoundary {T | T.ordinary})
    (flat : ∃ T : ImageTarget, T.ordinary ∧ ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y)
    (T : Fin t.card × Fin 4 → Type) [∀ l, AddCommGroup (T l)] [∀ l, Module k (T l)]
    (f : ∀ l, Basis (Fin 2) k (T l)) (y : ∀ l, H ≃ₗ[K] (K ⊗[k] T l))
    (qmap : ∀ l : Fin t.card × Fin 4, T l →ₗ[k] E (e l.1))
    (matrix : ∀ l, (LinearMap.toMatrix (f l) (d (e l.1)) (qmap l)).transpose =
      ((firstQuotientScale l.2 : F) • A l).map τ)
    (nat : ∀ l z, (qmap l).baseChange K (y l z) = x (e l.1) (p (op (firstQuotientArrow (2*inclD (specialN7ZetaEnd D₀ hD₀)+1) (inclD (specialN7JEnd D₀ hD₀ unitI hunitI)) l.2)) z))
    (lift : L₀ →+* K) (hlift : ∀ a, lift (algebraMap F L₀ a) = σ a)
    :
    let scaleCM := algebraMap k K (Classical.choose (firstScaleFromBase τ σ extend w))
    let hu : scaleCM^2 = σ ((-w-1)/2) - 1 := Classical.choose_spec (firstScaleFromBase τ σ extend w)
    let ζ := σ ((-w-1)/2)
    let hz : ζ^2+ζ+1=0 := (firstCMPlaceModel BV σ lift hlift w hw).1
    letI : (firstCMCurve ζ).IsElliptic := firstCMCurveEllipticN7 ζ hz
    let M := firstCMCurve ζ
    ∀ (cm : H ≃ₗ[K] (curveCech K M.CoordinateRing (pdInfinityRing M) (pdAffineIntersection M)).homology),
    let g := (traceTransportBasis M).equiv.trans cm.symm
    let P := Classical.choose (firstCMShiftCover ζ hz)
    let U := p (op (inclD (specialN7ZetaEnd D₀ hD₀)))
    ∀ (nat0 : cm (U (g (1,0))) = P.homologyMap () () (cm (g (1,0))))
      (nat1 : cm (U (g (0,1))) = P.homologyMap () () (cm (g (0,1))))
      (pair : H →ₗ[K] H →ₗ[K] K) (_comp : ∀ i a z, cup i (x i a) (x i z) = pair a z)
      (_norm : pair (g (1,0)) (g (0,1)) = 1),
    let b := Classical.choose (firstCMShiftTwo ζ scaleCM hz hu U cm nat0 nat1)
    let B₀ := Classical.choose (fixedUniqueMarked (I := Fin t.card) (F := F) (g₂ := g₂) (base := base) (extn := extn)
      (emb := emb) (s := s) (c := c) (auxProp := auxProp) (L₀ := L₀)
      g₃ data reference proj ker onto arch vc A uniform)
    ∀ (once : firstFixedWindows (fun l => (LinearMap.toMatrix b ((f l).baseChange K) (y l).toLinearMap).transpose) τΩ
      (fun l => !![(data (.inr l)).Λ (1,0),(data (.inr l)).Λ (0,1);(data (.inr l)).quasi (1,0),(data (.inr l)).quasi (0,1)])
      (threeShiftPeriods ref hli o) A B₀ σ)
    (V : α → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (bB : ∀ i, Basis (Fin 2) k (V i)) (changeBasis : ∀ i, E i ≃ₗ[k] V i)
    (W : α → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (src : ∀ i, W i ≃ₗ[K] (K ⊗[k] V i))
    (X : α → Over (Spec (.of (ResidueField BV)))) (Y : Over (Spec (.of (ResidueField BV))))
    [∀ i, IsReduced (X i).left] [∀ i, LocallyOfFiniteType (X i).hom]
    [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    (phi : ∀ i, X i ≅ Y)
    (xpt : ∀ i, (𝟙_ (Over (Spec (.of (ResidueField BV)))) ⟶ X i) → (spec i).toAffine.Point)
    (ypt : (𝟙_ (Over (Spec (.of (ResidueField BV)))) ⟶ Y) ≃ D₀.toAffine.Point)
    (hphi : ∀ i ∈ t, ∀ P, ypt (P ≫ (phi i).hom) = specialN7Pick spec D₀ hD₀ ss i (xpt i P))
    (crys : (Over (Spec (.of (ResidueField BV))))ᵒᵖ ⥤ ModuleCat.{0} K)
    (xc : ∀ i, crys.obj (Opposite.op (X i)) ≃ₗ[K] W i)
    (yc : crys.obj (Opposite.op Y) ≃ₗ[K] H)
    (quotNat : ∀ i ∈ t, ∀ z, (changeBasis i).toLinearMap.baseChange K (x i z) =
      src i (specialN7Red crys (xc i) yc (phi i) z))
    (action : ∀ i, traceEndRing (spec i).toAffine →+ Module.End K (W i))
    (act : ∀ i ∈ t, ∀ s : traceEndRing (spec i).toAffine, ∀ a : X i ⟶ X i,
      (∀ P, xpt i (P ≫ a) = s.val (xpt i P)) →
      specialN7Read crys (xc i) (xc i) a = action i s)
    (geo : ∀ r : traceEndRing D₀.toAffine, ∃ c : Y ⟶ Y,
      (∀ P, ypt (P ≫ c) = r.val (ypt P)) ∧
      specialN7Read crys yc yc c = p (op (inclD r))),
    Algebra.trdeg k (periodField k (fun i => Set.range (fun z : ↥(traceEndRing (spec i).toAffine) × Fin 2 × Fin 2 =>
      LinearMap.toMatrix ((bB i).baseChange K) ((bB i).baseChange K)
        ((src i).toLinearMap.comp ((action i z.1).comp (src i).symm.toLinearMap)) z.2.1 z.2.2)) t) =
      ((3*t.card : ℕ) : Cardinal) := by
  intro scaleCM hu ζ hz
  letI : (firstCMCurve ζ).IsElliptic := firstCMCurveEllipticN7 ζ hz
  intro M cm g P U nat0 nat1 pair comp norm b B₀ once V _ _ bB changeBasis W _ _ src
    X Y _ _ _ _ phi xpt ypt hphi crys xc yc quotNat action act geo
  obtain ⟨h,hx,hy,naturality,h0,h1⟩ := Classical.choose_spec
    (firstCMShiftTwo ζ scaleCM hz hu U cm nat0 nat1)
  have hnCM : scaleCM ≠ 0 := by
    intro hzero
    have he : ζ = 1 := sub_eq_zero.mp (by rw [show ζ - 1 = scaleCM^2 from hu.symm,hzero]; simp)
    have impossible := hz
    rw [he] at impossible
    norm_num at impossible
  have pairing : ∀ i, cup i (x i (b 0)) (x i (b 1)) = 1 := fun i =>
    firstCMScalePairComp g scaleCM hnCM b h0 h1 (x i) (cup i) (alt i) pair (comp i) norm
  have eqv := Classical.choose_spec (fixedUniqueMarked (I := Fin t.card) (F := F) (g₂ := g₂) (base := base) (extn := extn)
      (emb := emb) (s := s) (c := c) (auxProp := auxProp) (L₀ := L₀)
      g₃ data reference proj ker onto arch vc A uniform)
  have fixed := (eqv (fun B => firstFixedWindows (fun l => (LinearMap.toMatrix b ((f l).baseChange K) (y l).toLinearMap).transpose) τΩ
      (fun l => !![(data (.inr l)).Λ (1,0),(data (.inr l)).Λ (0,1);(data (.inr l)).quasi (1,0),(data (.inr l)).quasi (0,1)])
      (threeShiftPeriods ref hli o) A B σ)).mp once
  obtain ⟨flux,seed⟩ := firstSpectrumAtg completion extension boundary flat
  exact firstManyIntegralCMFunctor (F := F) (g₂ := g₂) (base := base)
    (extn := extn) (emb := emb) (s := s) (c := c) (auxProp := auxProp)
    (L₀ := L₀) (RefE := RefE)
    k dim t e b p hp E d x cup alt target pairing w hw ref hli o root hroot hwroot
    model refOrient g₃ data reference proj ker onto arch u vc compat BV D₀ count inclD ratEnd agree
    hD₀ unitI hunitI integral generic special hgeneric hspec countGen ga spec ss same targetMark
    dualC degree mark A uniform zeroEntry df per col₀ col₁ τ σ extend ζ scaleCM hz hu
    (firstCMPlaceModel BV σ lift hlift w hw).2.1 P () () h hx hy g naturality h0 h1
    flux seed T f y qmap matrix nat fixed V bB changeBasis W src
    X Y phi xpt ypt hphi crys xc yc quotNat action act geo

#print axioms firstScaleFromBase
#print axioms firstManyAtThreeFunctor
end Q484.Crystal.NeroFirstCopy
