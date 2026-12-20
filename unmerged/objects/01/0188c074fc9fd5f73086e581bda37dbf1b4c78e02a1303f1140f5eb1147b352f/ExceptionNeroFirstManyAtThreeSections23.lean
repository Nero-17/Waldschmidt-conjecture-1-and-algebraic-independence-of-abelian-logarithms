import Q484.Crystal.ExceptionNeroFirstManyAtThreeLocal23
import Q484.Crystal.ExceptionNeroFirstVeluMarkedRat23
import Q484.Crystal.ExceptionNeroSpecialN7LiftSource23
import Q484.Crystal.ExceptionNeroSpecialN7RedDiagram23
open Filter Topology Q484.Height.MarkedProjectionData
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
set_option Elab.async false
universe u₁ v₁
theorem firstManyAtThreeSections23 (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] {F K α D : Type} [Field F] [NumberField F] [Algebra F ℂ]
    [NormedField K] [CharZero K] [Algebra k K] [IsScalarTower ℚ k K] [IsAlgClosed K]
    [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] (dim : Module.finrank ℚ D = 4) (t : Finset α) (e : Fin t.card ≃ ↥t)

    {H : Type} [AddCommGroup H] [Module K H]
    (p : Dᵐᵒᵖ →+* Module.End K H) (hp : Function.Injective p)
    (E : α → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]
    (d : ∀ i, Basis (Fin 2) k (E i)) (x : ∀ i, H ≃ₗ[K] (K ⊗[k] E i))
    (cup : ∀ i, (K ⊗[k] E i) →ₗ[K] (K ⊗[k] E i) →ₗ[K] K) (alt : ∀ i z, cup i z z = 0)
    (target : ∀ i, cup i ((d i).baseChange K 0) ((d i).baseChange K 1) = 1)
    (w : F) (hw : w^2 = -3)
    {L₀ : Type} [Field L₀] [CharZero L₀] [Algebra.IsAlgebraic ℚ L₀] [IsAlgClosed L₀] [Algebra F L₀] [DecidableEq L₀] [Algebra L₀ ℂ] [IsScalarTower F L₀ ℂ] {RefE : Fin 3 → WeierstrassCurve.Affine F}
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
    [PerfectRing (ResidueField BV) 3]
    (law : TraceGenericFiber (ResidueField BV)) (mul : TraceMultiplyDegree 3 D₀.toAffine)
    (dualC : ∀ l : Fin t.card × Fin 4, Point (((markedShort (g₂ (.inr l)) (g₃ (.inr l))).baseChange L₀).baseChange ℂ) →+
      Point (((markedShort (g₂ (.inl l.1)) (g₃ (.inl l.1))).baseChange L₀).baseChange ℂ))
    (degree : ∀ l z, dualC l (vc l z) = firstDenominator l.2 ^ 2 • z)
    (A : Fin t.card × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (uniform : ∀ l z, vc l ((markedTransport (markedComplexCurve (F:=L₀)
        (g₂ (.inl l.1)) (g₃ (.inl l.1)))).symm (proj (.inl l.1) z)) =
      (markedTransport (markedComplexCurve (F:=L₀) (g₂ (.inr l)) (g₃ (.inr l)))).symm
        (proj (.inr l) (algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0)*z)))
    (zeroEntry : ∀ l, A l 0 1 = 0)
    (vector : ∀ l : Fin t.card × Fin 4, (extn (.inl l.1)).ambientPoints ℂ →+ (extn (.inr l)).ambientPoints ℂ)
    (localMap : Fin t.card × Fin 4 → ℂ × ℂ → ℂ × ℂ)
    (origin : ∀ l, localMap l 0 = 0)
    (diff : ∀ l, HasFDerivAt (localMap l)
      (firstPeriodVeluDF (A l) (firstQuotientScale l.2)).toContinuousLinearMap 0)
    (identity : ∀ l, ∀ᶠ z in 𝓝 (0 : ℂ × ℂ),
      (data (.inr l)).expV (localMap l z) = vector l ((data (.inl l.1)).expV z))
    (τ : F →+* k) (σ : F →+* K) (extend : ∀ a, algebraMap k K (τ a) = σ a)
    (extension : n7PositiveExtension)
    (boundary : n6PricedBoundary {T | T.ordinary})
    (flat : ∃ T : ImageTarget, T.ordinary ∧ ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y)
    (T : Fin t.card × Fin 4 → Type) [∀ l, AddCommGroup (T l)] [∀ l, Module k (T l)]
    (f : ∀ l, Basis (Fin 2) k (T l)) (y : ∀ l, H ≃ₗ[K] (K ⊗[k] T l))
    (lift : L₀ →+* K) (hlift : ∀ a, lift (algebraMap F L₀ a) = σ a)
    : ∀ (V : α → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (bB : ∀ i, Basis (Fin 2) k (V i)) (changeBasis : ∀ i, E i ≃ₗ[k] V i)
    (W : α → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (src : ∀ i, W i ≃ₗ[K] (K ⊗[k] V i))
    (X : α → Over (Spec (.of (ResidueField BV)))) (Y : Over (Spec (.of (ResidueField BV))))
    [∀ i, IsReduced (X i).left] [∀ i, LocallyOfFiniteType (X i).hom]
    [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    (phi : ∀ i, X i ≅ Y)
    (xpt : ∀ i, (𝟙_ (Over (Spec (.of (ResidueField BV)))) ⟶ X i) → (spec i).toAffine.Point)
    [GrpObj Y] [AlgebraicGeometry.IsReduced Y.left]
    (pt : (𝟙_ (Over (Spec (.of (ResidueField BV)))) ⟶ Y) ≃* Multiplicative D₀.toAffine.Point)
    (hphi : ∀ i ∈ t, ∀ P, (pt (P ≫ (phi i).hom)).toAdd = specialN7Pick spec D₀ hD₀ ss i (xpt i P))
    (crys : (Over (Spec (.of (ResidueField BV))))ᵒᵖ ⥤ ModuleCat.{0} K)
    (xc : ∀ i, crys.obj (Opposite.op (X i)) ≃ₗ[K] W i)
    (yc : crys.obj (Opposite.op Y) ≃ₗ[K] H)
    (action : ∀ i, traceEndRing (spec i).toAffine →+ Module.End K (W i))
    (act : ∀ i ∈ t, ∀ s : traceEndRing (spec i).toAffine, ∀ a : X i ⟶ X i,
      (∀ P, xpt i (P ≫ a) = s.val (xpt i P)) →
      specialN7Read crys (xc i) (xc i) a = action i s)
    (geo : ∀ r : traceEndRing D₀.toAffine, ∃ c : Y ⟶ Y,
      (∀ P, (pt (P ≫ c)).toAdd = r.val (pt P).toAdd) ∧
      specialN7Read crys yc yc c = p (op (inclD r)))
    {C : Type u₁} [Category.{v₁} C]
    (red : C ⥤ Over (Spec (.of (ResidueField BV)))) (dr : Cᵒᵖ ⥤ ModuleCat.{0} k)
    (compare : red.op ⋙ crys ≅ dr ⋙ specialN7Extend k K)
    (S : Fin t.card → C) (T' : Fin t.card × Fin 4 → C)
    (arrow : ∀ l : Fin t.card × Fin 4, S l.1 ⟶ T' l)
    (sm : ∀ i, red.obj (S i) ≅ X (e i)) (tm : ∀ l, red.obj (T' l) ≅ Y)
    (sa : ∀ i, dr.obj (Opposite.op (S i)) ≃ₗ[k] E (e i))
    (ta : ∀ l, dr.obj (Opposite.op (T' l)) ≃ₗ[k] T l)
    (ordinary : ∀ i, src (e i) = specialN7Comparison red crys (dr ⋙ specialN7Extend k K) compare
      (sm i) (xc (e i))
      (specialN7SrcCoordinates (LinearEquiv.baseChange k K _ _ (sa i)) (changeBasis (e i))))
    (source : ∀ i, x (e i) = specialN7Comparison red crys (dr ⋙ specialN7Extend k K) compare
      ((sm i).trans (phi (e i))) yc (LinearEquiv.baseChange k K _ _ (sa i)))
    (dest : ∀ l, y l = specialN7Comparison red crys (dr ⋙ specialN7Extend k K) compare
      (tm l) yc (LinearEquiv.baseChange k K _ _ (ta l))),
    let qmap := fun l : Fin t.card × Fin 4 => (sa l.1).toLinearMap.comp
      ((dr.map (arrow l).op).hom.comp (ta l).symm.toLinearMap)
    ∀ (matrix : ∀ l, (LinearMap.toMatrix (f l) (d (e l.1)) (qmap l)).transpose =
      ((firstQuotientScale l.2 : F) • A l).map τ),
    let β := firstPeriodPointMaps (specialN7JEnd D₀ hD₀ unitI hunitI).val
      (firstPeriodPointW (specialN7ZetaEnd D₀ hD₀).val)
    let sourceMark := fun i => (specialN7Identify (same i)).trans (specialN7Pick spec D₀ hD₀ ss (e i).val)
    let φ := fun l : Fin t.card × Fin 4 => (ga (.inr l)).toAddMonoidHom.comp
      ((u l).comp (ga (.inl l.1)).symm.toAddMonoidHom)
    let r₀ := Classical.choose (firstPeriodIntegralFamily BV integral generic special hgeneric hspec countGen count)
    (∀ l x, x ∈ (φ l).ker ↔ 4900 • x = 0 ∧ β l.2 (sourceMark l.1 (r₀ (.inl l.1) x)) = 0) →
    (∀ l [Fintype (φ l).ker] [DecidableEq (φ l).ker], ∀ x, x ∉ (φ l).ker →
      affineCoords (generic (.inr l)).toAffine (φ l x) false =
        (∑ h : (φ l).ker, affineCoords (generic (.inl l.1)).toAffine (x+h.val) false) -
          ∑ h ∈ Finset.univ.erase (0:(φ l).ker), affineCoords (generic (.inl l.1)).toAffine h.val false ∧
      affineCoords (generic (.inr l)).toAffine (φ l x) true =
        ∑ h : (φ l).ker, affineCoords (generic (.inl l.1)).toAffine (x+h.val) true) →
    (∀ (l : Fin t.card × Fin 4) (dst : (special (.inr l)).toAffine.Point ≃+ D₀.toAffine.Point),
      TraceRationalMap dst.toAddMonoidHom → TraceRationalMap dst.symm.toAddMonoidHom →
      (∀ z, dst (r₀ (.inr l) (φ l z)) =
        (firstQuotientArrow (2*specialN7ZetaEnd D₀ hD₀+1) (specialN7JEnd D₀ hD₀ unitI hunitI) l.2).val
          (sourceMark l.1 (r₀ (.inl l.1) z))) →
      ∃ (O : C) (basePoint : 𝟙_ (Over (Spec (.of (ResidueField BV)))) ⟶ red.obj O)
        (liftS : (generic (.inl l.1)).toAffine.Point → (O ⟶ S l.1))
        (liftT : (generic (.inr l)).toAffine.Point → (O ⟶ T' l)),
        (∀ z, liftS z ≫ arrow l = liftT (φ l z)) ∧
        (∀ z, (specialN7Identify (same l.1)).symm
          (xpt (e l.1) ((basePoint ≫ red.map (liftS z)) ≫ (sm l.1).hom)) = r₀ (.inl l.1) z) ∧
        (∀ z, (pt (basePoint ≫ red.map (liftT z) ≫ (tm l).hom)).toAdd = dst (r₀ (.inr l) z))) →
    let scaleCM := algebraMap k K (Classical.choose (firstScaleFromBase τ σ extend w))
    let hu : scaleCM^2 = σ ((-w-1)/2) - 1 := Classical.choose_spec (firstScaleFromBase τ σ extend w)
    let ζ := σ ((-w-1)/2)
    let hz : ζ^2+ζ+1=0 := (firstCMPlaceModel BV σ lift hlift w hw).1
    letI : (firstCMCurve ζ).IsElliptic := firstCMCurveEllipticN7 ζ hz
    let M := firstCMCurve ζ
    ∀ (cm : H ≃ₗ[K] (curveCech K M.CoordinateRing (pdInfinityRing M) (pdAffineIntersection M)).homology),
    let g := (traceTransportBasis M).equiv.trans cm.symm
    let U := p (op (inclD (specialN7ZetaEnd D₀ hD₀)))
    let z := Classical.choose (firstCMPlaceModel BV σ lift hlift w hw).2.2
    ∀ (G : Matrix (Fin 2) (Fin 2) BV)
      (read : ∀ n (h : (algebraMap BV (firstCMLevelRing BV n) z)^2 + algebraMap BV (firstCMLevelRing BV n) z + 1 = 0),
        letI := firstCMMapGood BV (algebraMap BV (firstCMLevelRing BV n)) _ h
        firstCMShiftReadN7 (algebraMap BV (firstCMLevelRing BV n) z) h (n+1) (firstCMLevelNil BV n)
          (G.map (algebraMap BV (firstCMLevelRing BV n))))
      (actG : G.map (lift.comp BV.toSubring.subtype) = traceTransportRowMatrix
        (g.symm.toLinearMap.comp (U.comp g.toLinearMap)))
      (m : α → BV)
      (rows : ∀ i, cup i (x i (g (1,0))) (x i (g (0,1))) = lift (m i : L₀))
      (layers : ∀ i n, (-3 : firstCMLevelRing BV n) * algebraMap BV (firstCMLevelRing BV n) (m i) = -3),
    let natural := firstCMLevelNatPD BV σ lift hlift w hw G scaleCM hu read cm U actG
    let b := Classical.choose (firstCMShiftTwo ζ scaleCM hz hu U cm natural.1 natural.2)
    let B₀ := Classical.choose (fixedUniqueMarked (I := Fin t.card) (F := F) (g₂ := g₂) (base := base) (extn := extn)
      (emb := emb) (s := s) (c := c) (auxProp := auxProp) (L₀ := L₀)
      g₃ data reference proj ker onto arch vc A uniform)
    ∀ (a : F) (_ : a^2 = (-w-1)/2-1)
      (_ : ∀ (l : Fin t.card × Fin 4) (r : Fin 2), ((f l).baseChange K).repr (y l (g (1,0))) r ∈ fixedUniqueClosure σ)
      (_ : ∀ (l : Fin t.card × Fin 4) (r : Fin 2), ((f l).baseChange K).repr (y l (g (0,1))) r ∈ fixedUniqueClosure σ)
      (_ : ∀ l : Fin t.card × Fin 4, ((f l).baseChange K).repr (y l (g (1,0))) 0 * ((f l).baseChange K).repr (y l (g (0,1))) 1 -
        ((f l).baseChange K).repr (y l (g (1,0))) 1 * ((f l).baseChange K).repr (y l (g (0,1))) 0 = 1)
      (inputs : ∀ (R : Fin t.card × Fin 4 → Matrix (Fin 2) (Fin 2) ℤ),
        (∀ l, (R l).map (Int.castRingHom ℚ) = (firstQuotientScale l.2 : ℚ) • B₀ l) →
        (∀ l : Fin t.card × Fin 4, ∀ a b : ℤ, algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0) *
          (data (.inl l.1)).Λ (a,b) = (data (.inr l)).Λ (R l 0 0*a + R l 0 1*b,R l 1 0*a + R l 1 1*b)) →
        firstClosurePacket23 (fun l => (LinearMap.toMatrix b ((f l).baseChange K) (y l).toLinearMap).transpose) τΩ
      (fun l => !![(data (.inr l)).Λ (1,0),(data (.inr l)).Λ (0,1);(data (.inr l)).quasi (1,0),(data (.inr l)).quasi (0,1)])
      (threeShiftPeriods ref hli o) A B₀ σ),
    Algebra.trdeg k (periodField k (fun i => Set.range (fun z : ↥(traceEndRing (spec i).toAffine) × Fin 2 × Fin 2 =>
      LinearMap.toMatrix ((bB i).baseChange K) ((bB i).baseChange K)
        ((src i).toLinearMap.comp ((action i z.1).comp (src i).symm.toLinearMap)) z.2.1 z.2.2)) t) =
      ((3*t.card : ℕ) : Cardinal) := by
  intro V _ _ bB changeBasis W _ _ src X Y _ _ _ _ phi xpt _ _ pt hphi crys xc yc action act geo
  intro C _ red dr compare S T' arrow sm tm sa ta ordinary source dest qmap matrix
  intro β sourceMark φ r₀ hker coords sections
  have reduction := Classical.choose_spec (firstPeriodIntegralFamily BV integral generic special hgeneric hspec countGen count)
  have values : ∀ l : Fin t.card × Fin 4, ∀ P : 𝟙_ (Over (Spec (.of (ResidueField BV)))) ⟶ red.obj (S l.1),
      (pt (P ≫ red.map (arrow l) ≫ (tm l).hom)).toAdd =
        (firstQuotientArrow (2*specialN7ZetaEnd D₀ hD₀+1) (specialN7JEnd D₀ hD₀ unitI hunitI) l.2).val
          (pt (P ≫ ((sm l.1).trans (phi (e l.1))).hom)).toAdd := by
    intro l
    letI : Finite (φ l).ker := firstVeluKerFiniteAt countGen (generic (.inl l.1)) (φ l)
      (fun z hz => ((hker l z).mp hz).1)
    letI : Fintype (φ l).ker := Fintype.ofFinite _
    letI : Infinite (special (.inl l.1)).toAffine.Point := infinite_affine_points _
    letI : CharP (special (.inl l.1)).toAffine.FunctionField 3 := trace_field_char 3 _
    obtain ⟨dst, hd, hi, mark⟩ := firstVeluMarkedRat23 (R := ↥BV) BV.toSubring.subtype (residue BV)
      (generic (.inl l.1)) (generic (.inr l)) (special (.inl l.1)) (special (.inr l))
      (r₀ (.inl l.1)) (r₀ (.inr l)) (reduction.2.1 _) (reduction.2.1 _) (reduction.1 _)
      (φ l).ker (reduction.2.2 _) (φ l) rfl (coords l) law D₀ hD₀ unitI hunitI
      spec ss (e l.1).val (same l.1) l.2 count mul (hker l)
    have matchD := mark (r₀ (.inl l.1)) (r₀ (.inr l)) (reduction.2.1 _) (reduction.2.1 _)
    obtain ⟨O, basePoint, liftS, liftT, comp, hS, hT⟩ := sections l dst hd hi matchD
    have srcRead := specialN7LiftSource23 (sm l.1) (phi (e l.1)) D₀.toAffine pt
      (specialN7Identify (same l.1)) (specialN7Pick spec D₀ hD₀ ss (e l.1).val)
      (xpt (e l.1)) (hphi _ (e l.1).property)
    let point := fun P : 𝟙_ (Over (Spec (.of (ResidueField BV)))) ⟶ red.obj (S l.1) =>
      (specialN7Identify (same l.1)).symm (xpt (e l.1) (P ≫ (sm l.1).hom))
    have reduce := specialN7RedDiagram23 red (arrow l) (tm l) D₀.toAffine pt
      (r₀ (.inl l.1)) (r₀ (.inr l)) (φ l) dst point srcRead.1 basePoint liftS liftT comp hS hT
    exact specialN7LiftRead23 red (arrow l) (sm l.1) (phi (e l.1)) (tm l) D₀.toAffine pt
      (specialN7ZetaEnd D₀ hD₀) (specialN7JEnd D₀ hD₀ unitI hunitI) l.2
      (r₀ (.inl l.1)) (r₀ (.inr l)) (φ l) (sourceMark l.1) dst
      (reduction.1 _) point srcRead.2 reduce matchD
  intro scaleCM hu ζ hz
  letI : (firstCMCurve ζ).IsElliptic := firstCMCurveEllipticN7 ζ hz
    let M := firstCMCurve ζ
    ∀ (cm : H ≃ₗ[K] (curveCech K M.CoordinateRing (pdInfinityRing M) (pdAffineIntersection M)).homology),
    let g := (traceTransportBasis M).equiv.trans cm.symm
    let U := p (op (inclD (specialN7ZetaEnd D₀ hD₀)))
    let z := Classical.choose (firstCMPlaceModel BV σ lift hlift w hw).2.2
    ∀ (G : Matrix (Fin 2) (Fin 2) BV)
      (read : ∀ n (h : (algebraMap BV (firstCMLevelRing BV n) z)^2 + algebraMap BV (firstCMLevelRing BV n) z + 1 = 0),
        letI := firstCMMapGood BV (algebraMap BV (firstCMLevelRing BV n)) _ h
        firstCMShiftReadN7 (algebraMap BV (firstCMLevelRing BV n) z) h (n+1) (firstCMLevelNil BV n)
          (G.map (algebraMap BV (firstCMLevelRing BV n))))
      (actG : G.map (lift.comp BV.toSubring.subtype) = traceTransportRowMatrix
        (g.symm.toLinearMap.comp (U.comp g.toLinearMap)))
      (m : α → BV)
      (rows : ∀ i, cup i (x i (g (1,0))) (x i (g (0,1))) = lift (m i : L₀))
      (layers : ∀ i n, (-3 : firstCMLevelRing BV n) * algebraMap BV (firstCMLevelRing BV n) (m i) = -3),
    let natural := firstCMLevelNatPD BV σ lift hlift w hw G scaleCM hu read cm U actG
    let b := Classical.choose (firstCMShiftTwo ζ scaleCM hz hu U cm natural.1 natural.2)
    let B₀ := Classical.choose (fixedUniqueMarked (I := Fin t.card) (F := F) (g₂ := g₂) (base := base) (extn := extn)
      (emb := emb) (s := s) (c := c) (auxProp := auxProp) (L₀ := L₀)
      g₃ data reference proj ker onto arch vc A uniform)
    ∀ (a : F) (_ : a^2 = (-w-1)/2-1)
      (_ : ∀ (l : Fin t.card × Fin 4) (r : Fin 2), ((f l).baseChange K).repr (y l (g (1,0))) r ∈ fixedUniqueClosure σ)
      (_ : ∀ (l : Fin t.card × Fin 4) (r : Fin 2), ((f l).baseChange K).repr (y l (g (0,1))) r ∈ fixedUniqueClosure σ)
      (_ : ∀ l : Fin t.card × Fin 4, ((f l).baseChange K).repr (y l (g (1,0))) 0 * ((f l).baseChange K).repr (y l (g (0,1))) 1 -
        ((f l).baseChange K).repr (y l (g (1,0))) 1 * ((f l).baseChange K).repr (y l (g (0,1))) 0 = 1)
      (inputs : ∀ (R : Fin t.card × Fin 4 → Matrix (Fin 2) (Fin 2) ℤ),
        (∀ l, (R l).map (Int.castRingHom ℚ) = (firstQuotientScale l.2 : ℚ) • B₀ l) →
        (∀ l : Fin t.card × Fin 4, ∀ a b : ℤ, algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0) *
          (data (.inl l.1)).Λ (a,b) = (data (.inr l)).Λ (R l 0 0*a + R l 0 1*b,R l 1 0*a + R l 1 1*b)) →
        firstClosurePacket23 (fun l => (LinearMap.toMatrix b ((f l).baseChange K) (y l).toLinearMap).transpose) τΩ
      (fun l => !![(data (.inr l)).Λ (1,0),(data (.inr l)).Λ (0,1);(data (.inr l)).quasi (1,0),(data (.inr l)).quasi (0,1)])
      (threeShiftPeriods ref hli o) A B₀ σ),
    Algebra.trdeg k (periodField k (fun i => Set.range (fun z : ↥(traceEndRing (spec i).toAffine) × Fin 2 × Fin 2 =>
      LinearMap.toMatrix ((bB i).baseChange K) ((bB i).baseChange K)
        ((src i).toLinearMap.comp ((action i z.1).comp (src i).symm.toLinearMap)) z.2.1 z.2.2)) t) =
      ((3*t.card : ℕ) : Cardinal) := by
  intro V _ _ bB changeBasis W _ _ src X Y _ _ _ _ phi xpt _ _ pt hphi crys xc yc action act geo
  intro C _ red dr compare S T' arrow sm tm sa ta ordinary source dest pull values
  intro β sourceMark φ r₀ hker coords scaleCM hu ζ hz
  letI : (firstCMCurve ζ).IsElliptic := firstCMCurveEllipticN7 ζ hz
  intro M cm g U z G read actG m rows layers natural b B₀ a ha hu₀ hu₁ huv inputs
  exact firstManyAtThreeLocal23 (F := F) (g₂ := g₂) (base := base) (extn := extn)
    (emb := emb) (s := s) (c := c) (auxProp := auxProp) (L₀ := L₀) (RefE := RefE)
    k dim t e p hp E d x cup alt target w hw
    ref hli o root hroot hwroot model refOrient g₃ data reference proj ker onto arch
    u vc compat BV D₀ count inclD ratEnd agree hD₀ unitI hunitI
    integral generic special hgeneric hspec countGen ga spec ss same law mul dualC degree
    A uniform zeroEntry vector localMap origin diff identity τ σ extend extension boundary flat T f y qmap matrix
    lift hlift V bB changeBasis W src X Y phi xpt pt hphi crys xc yc action act geo
    red dr compare S T' arrow sm tm sa ta ordinary source dest (fun _ => rfl) values
    hker coords cm G read actG m rows layers
    a ha hu₀ hu₁ huv inputs

#print axioms firstManyAtThreeSections23
end Q484.Crystal.NeroFirstCopy
