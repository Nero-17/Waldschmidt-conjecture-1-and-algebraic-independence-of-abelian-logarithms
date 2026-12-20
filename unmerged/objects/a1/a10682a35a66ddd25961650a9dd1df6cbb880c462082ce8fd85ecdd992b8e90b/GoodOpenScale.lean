import Q484.HeightFull.PrescribedFullScale
import Q484.HeightFull.BiextensionFrame
import Q484.Mixed.Divisible
import Q484.SignedFull.PoincareFullScale
import Q484.HeightFull.GoodOpenPoincare
import Q484.HeightFull.SingleKernel
import Q484.HeightFull.TowerDivision
import Q484.HeightFull.Tower
open NumberField IsLocalRing
open CategoryTheory.Limits
open Filter Q484.Criterion
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Height.IntegralTorus Q484.Main Q484.Signed Q484.Scales Q484.Division IntermediateField
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits cartierFact
variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K] [NumberField K] [DecidableEq K] [Field L] [CharZero L] [Algebra K L] 
   [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic]
  (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
  (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

local notation "El" => Point (W.baseChange L)
local notation "BaseCoord" => algebraicBettiBasis W L exp Λ hexp hinj exactness
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem prescribed_poincare_good_open_scale
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ El)
    (hb₀ : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) y, identify (g • y) = g • identify y)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (n : ℤ) (nonzero : n ≠ 0)
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (skew : ∀ i j, E i j = -E j i) (unit : IsUnit E.det)
    (P : I → W.Point)
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (sections : ∀ j, ∀ y : B.left, ∃ U : B.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ (S j).left, s ≫ (f j).left = U.ι)
    (kernel₁ : ∀ j, IsPullback (incl j) (lineBase _) (f j) 1)
    (mul : ∀ j (a b : Additive Lˣ), unitPoint K L Unit (fun _ => a+b) ≫ incl j =
      (unitPoint K L Unit (fun _ => a) ≫ incl j) * (unitPoint K L Unit (fun _ => b) ≫ incl j))
    (proj : ((fun k => identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) k)
      (restrictPoints G (fieldPointArrow K L) R)))) =
      fun j => weierstrassBasePoint W L (P j))
    (ho : letI : TopologicalSpace El := ⊥
          let div := divisionOfPeriods W exp Λ hexp hinj exactness
          IsOpen ((adelicKummerMap W L P (markedDivisionTower W P div)
            (markedDivisionTower_start W P div) (markedDivisionTower_step W P div)).range : Set (adelicTate I El)))
    (frames : ∀ incMap : ∀ j, Additive Lˣ →+ fieldRows (S j) L,
      (∀ j z, (incMap j z).toMul = unitPoint K L Unit (fun _ => z) ≫ incl j) →
      let div := divisionOfPeriods W exp Λ hexp hinj exactness
      let tower := markedDivisionTower W P div
      let start := markedDivisionTower_start W P div
      let ha := torsionCountOfPeriods W exp Λ hexp hinj exactness
      ∀ᶠ l : Nat.Primes in Filter.cofinite,
    let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    ∃
    (e : killedBy l.val El →+ (killedBy l.val El →+ killedBy l.val (Additive Lˣ)))
    (alt : ∀ v, e v v = 0)
    (comparison : ∀ (x y : killedBy l.val El),
      x.val = (periodTower W L exp Λ hexp hinj exactness ha).val l 0 0 →
      y.val = (periodTower W L exp Λ hexp hinj exactness ha).val l 0 1 →
      algebraMap L ℂ ((e x y).val.toMul : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((-E 0 1 : ℤ) : ℂ) / l.val))
    (weil : ∀ (g : (weierstrassKernel W L l.val)) v w, torsionTranslate l.val g (e v w) =
      e (torsionTranslate l.val g v) (torsionTranslate l.val g w)),
    Nonempty (∀ j : PairIndex I, BiextensionFibres l.val (weierstrassBasePoint W L (P j.val.2))
      ⟨tower l 0 j.val.2, start l j.val.2⟩
      (weierstrassKernel_base W L l.val (P j.val.2)) (incMap j) (π j) e))
    (r₀ : ℕ) (w : Col I (PairIndex I) → ℂ)
    (hw₀ : w .scalar ≠ 0) {b : ℕ} (hb : 0 < b) {j : ℕ → ℕ}
    (stop : ∀ᶠ t in atTop, let d := Fintype.card (MarkWord I (PairIndex I) (2*r₀))
      markStopped r₀ d w (cutoff b t) (level b d t) (j t))
    [Algebra.IsAlgebraic K L] [IsGalois K L]
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]
    (ground : IntermediateField K L) [FiniteDimensional K ground]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ s, IsMonHom (Pi.π (fun _ : I => B) s)]
    (c : schemeTorus K (PairIndex I) ⟶ G)
    (kernel : c ≫ arrow = lineBase _ ≫ 1)
    (hc : ∀ j, c ≫ v ≫ Pi.π S j = torusProjection K (PairIndex I) j ≫ incl j)
    {RModel : Type} [CommRing RModel]
    (s : 𝓞 K) (hs : s ≠ 0) [Algebra (𝓞 K) RModel] [IsLocalization.Away s RModel]
    [Mono (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) RModel)))]
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) RModel)))]
    {X Y Z : Over (Spec (.of RModel))} [GrpObj X] [IsCommMonObj X]
    [GrpObj Y] [IsCommMonObj Y] [GrpObj Z] [IsCommMonObj Z] [IsSeparated Y.hom] [IsSeparated X.hom]
    (π : X ⟶ Z) [IsMonHom π] (pr : I → (Z ⟶ Y)) [∀ s, IsMonHom (pr s)]
    (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr))
    (EModel MModel : (PairIndex I) → Over Z.left) (zero : ∀ j, Z.left ⟶ (EModel j).left)
    (hz : ∀ j, zero j ≫ (EModel j).hom = 𝟙 Z.left)
    (i : ∀ j, MModel j ⟶ EModel j) [∀ j, IsOpenImmersion (i j).left]
    (complement : ∀ j, Set.range (i j).left = (Set.range (zero j))ᶜ)
    (lp : ∀ j, Over.mk π.left ⟶ MModel j)
    (lf : IsLimit (Fan.mk (f := MModel) (Over.mk π.left) lp))
    (charts : ∀ j, ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧ LineChart (EModel j) (zero j) U)
    (incR : schemeTorus RModel (PairIndex I) ⟶ X) (t : schemeTorus RModel (PairIndex I) ⟶ Over.mk (𝟙 (Spec (.of RModel))))
    (kerSq : IsPullback incR t π 1)
    [LocallyOfFiniteType X.hom]
    (g : G.left ⟶ X.left)
    (hg : g ≫ X.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) RModel)) =
      G.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))
    (finite : ∀ N : ℕ, N ≠ 0 → IsFinite (modelMultiply Y N).left)
    (etale : ∀ N : ℕ, N ≠ 0 →
      Etale (modelMultiply ((Over.pullback (invertMultiply RModel N)).obj Y) N).left)
    (compare : ∀ (H : IntermediateField K L) (O : Type) [CommRing O] [IsDomain O]
      [Algebra O H] [IsFractionRing O H] (b : RModel →+* O),
      (∀ x : 𝓞 K, algebraMap O H (b (algebraMap (𝓞 K) RModel x)) = algebraMap K H x) →
      let f := Spec.map (CommRingCat.ofHom b)
      let F := Over.pullback f
      letI := b.toAlgebra
      let tH := Spec.map (CommRingCat.ofHom (algebraMap O H))
      let inc := torusLift RModel O (PairIndex I) ≫ F.map incR
      ∃ (e : (Over.pullback (fieldSpecMap K H)).obj G ≅ (Over.pullback tH).obj (F.obj X))
        (d : (Over.pullback (fieldSpecMap K H)).obj B ≅ (Over.pullback tH).obj (F.obj Y)),
        IsMonHom e.hom ∧ IsMonHom d.hom ∧
        e.hom.left ≫ pullback.fst (F.obj X).hom tH ≫ pullback.fst X.hom f =
          pullback.fst G.hom (fieldSpecMap K H) ≫ g ∧
        (∀ j : I, (Over.pullback (fieldSpecMap K H)).map (arrow ≫ Pi.π (fun _ : I => B) j) ≫ d.hom =
          e.hom ≫ (Over.pullback tH).map (F.map π ≫ F.map (pr j))) ∧
        torusLift K H (PairIndex I) ≫ (Over.pullback (fieldSpecMap K H)).map c ≫ e.hom =
          torusLift O H (PairIndex I) ≫ (Over.pullback tH).map inc)
    {k₁ width : ℕ} (hk : 2 ≤ k₁) (hw : 0 < width)
    {C₀ E₀ T₀ E₁ : ℝ} (hC₀ : 1 ≤ C₀)
    (hT₀ : C₀+1 < T₀) (hE₀ : C₀ ≤ E₀) (hE₁ : 2 ≤ E₁)
    (size : ℕ) (p : ℕ) (hp : p.Prime) (a : ℝ) (haPos : 0 < a)
    (ha₀ : 1 / (b : ℝ) ≤ a) :
    ∃ (incMap : ∀ j, Additive Lˣ →+ fieldRows (S j) L)
      (hex : ∀ j y, identify (mapFieldPoints (L := L) (f j) y) = 0 ↔ ∃ z, incMap j z = y),
    (∀ j z, (incMap j z).toMul = unitPoint K L Unit (fun _ => z) ≫ incl j) ∧
    let ha := torsionCountOfPeriods W exp Λ hexp hinj exactness
    let d := Fintype.card (MarkWord I (PairIndex I) (2*r₀))
    let H := cutoff b
    let levels := level b d
    let base := fun _ : Fin (2*r₀) => (Col.scalar : Col I (PairIndex I))
    let pool := scaledPool b j
    letI : ∀ t, ∀ l : ↥(pool t), Fact l.val.Prime :=
      fun t l => ⟨(Finset.mem_filter.mp l.property).2⟩
    let deg := fun t => degree b t (j t)
    let y := fun t => window b t (j t)
    let r := fun t => count b t (j t)
    let forms := fun t => stageForms (symmetryForms (Col I (PairIndex I)) (2*r₀))
      (pureCoordinates (2*r₀) w) (H t) (stageError d (levels t)) (j t)
    ∃ (seq q : ℕ → ℕ) (_ : PaperScale seq deg) (nz : ∀ t, NeZero (seq t ^ k₁))
      (hq : ∀ t, q t ∣ (seq t ^ k₁)) (hd : ∀ t, ∀ l : ↥(pool t), l.val ∣ (seq t ^ k₁)),
    letI := nz
    (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
      ConditionedAt base (pureCoordinates (2*r₀) w) (forms t) (pool t) p k₁
        (stageSize d (levels t) (j t)) (q t)) ∧
    (-E 0 1 = 1 ∨ -E 0 1 = -1) ∧
    ∃ (fieldC : ℝ) (fields : ℕ → IntermediateField K L)
      (fin : ∀ t, FiniteDimensional K (fields t))
      (normal : ∀ t, Normal K (fields t)),
    (∀ t, ground ≤ fields t) ∧
    let M := fun t => ↥(fields t)
    letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
    letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
    letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
    (∀ᶠ t in atTop, (Module.finrank ℚ (M t) : ℝ) + Q484.Division.rootDiscr (M t) ≤
      fieldC * (seq t : ℝ) ^ (k₁ * (labelExponent I + 2))) ∧
    (∀ t, Function.Surjective (torsionProjection (seq t ^ k₁) (towerPoints K (M t) L G))) ∧
    (∀ t, Function.Surjective (torsionProjection (seq t ^ k₁) (towerPoints K (M t) L B))) ∧
    (∃ Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))),
      ∀ t, (seq t ^ k₁) • Q t = restrictPoints G (fieldPointArrow K (M t)) R) ∧
    let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
      (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
    let i := realizedInjection π incMap hex φ
    let p := realizedProjection π φ
    ∀ (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
      (hQ : ∀ t, (seq t ^ k₁) • Q t = restrictPoints G (fieldPointArrow K (M t)) R)
      (β : ∀ t, killedBy ((seq t ^ k₁)) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod ((seq t ^ k₁)) × ZMod ((seq t ^ k₁)))
      (basis : ∀ t, killedBy ((seq t ^ k₁)) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I ((seq t ^ k₁)))
      (hbetti : ∀ t z, (basis t z).1 = coordinateKilledBy (seq t ^ k₁) I
        (BaseCoord (seq t ^ k₁) (NeZero.ne _) (ha _ (NeZero.ne _)))
        (torsionProjection (seq t ^ k₁) p (torsionProjection (seq t ^ k₁) (towerPoints K (M t) L G) z)))
      (ktor : ∀ t z w, torsionProjection (seq t ^ k₁) (towerPoints K (M t) L G) z =
          torsionProjection (seq t ^ k₁) i w →
        (basis t z).2 = coordinateKilledBy (seq t ^ k₁) (PairIndex I)
          (canonicalBettiRoot L (seq t ^ k₁) (NeZero.ne _)) w),
    let σ := fun t => wordRepresentation (2*r₀)
      (columnProduct (columnLinear ((seq t ^ k₁)) (restrictPoints G (fieldPointArrow K (M t)) R)
        (Q t) (hQ t) (fun g : M t ≃ₐ[K] M t => smul_extendPoints g R) (basis t))
        (pureRepresentation ((seq t ^ k₁)) (β t)))
    let F := fun t => stageForms (symmetryForms (Col I (PairIndex I)) (2*r₀)) (pureCoordinates (2*r₀) w)
      (H t) (stageError (Fintype.card (MarkWord I (PairIndex I) (2*r₀))) (levels t)) (j t)
    let W := fun t (p : ↥(pool t)) => reducedEquationLattice p.val (F t)
    ∀ (B : ∀ t, ∀ p : ↥(pool t), Submodule (ZMod p.val) (MarkWord I (PairIndex I) (2*r₀) → ZMod p.val))
      [∀ t, ∀ p : ↥(pool t), Fintype (B t p →ₗ[ZMod p.val] W t p)]
      (h : ∀ t, ∀ p : ↥(pool t), IsCompl (W t p) (B t p)),
      (∀ᶠ t in atTop, ∀ z : ∀ p : ↥(pool t), B t p →ₗ[ZMod p.val] W t p,
        OrbitCharts k₁ width a C₀ E₀ T₀ E₁ fieldC (k₁ * (labelExponent I + 2)) size (seq t) (deg t)
          base (pool t) (hq t) (hd t) (F t) (B t) (h t)
          (σ t) (r t) (y t) z) →
      StoppedOrbit (fun j : PairIndex I => j.val.1) (fun j => j.val.2) (-E 0 1) n r₀ w H j levels := by
  choose incMap hi surj inj hex inc using fun j =>
    single_kernel_fields W identify (f j) (sections j) (incl j) _ (kernel₁ j) (mul j)
  refine ⟨incMap,hex,hi,?_⟩
  obtain ⟨T',models'⟩ := poincare_models_good_open f arrow v sq identify incMap hex R
    c kernel incl hc hi s hs π pr fan EModel MModel zero hz i complement lp lf charts incR t kerSq g hg finite etale compare
  let div := divisionOfPeriods W exp Λ hexp hinj exactness
  refine prescribed_poincare_full_scale W exp Λ hexp hinj exactness
    (torsionCountOfPeriods W exp Λ hexp hinj exactness) G B f arrow v sq identify hb₀ R n nonzero E
    skew unit P (markedDivisionTower W P div) (markedDivisionTower_start W P div)
    (markedDivisionTower_step W P div) incMap surj inj hex (fun l g j => inc j l g) proj ho div ?_
    r₀ w hw₀ hb stop ground T' models' hk hw hC₀ hT₀ hE₀ hE₁ size p hp a haPos ha₀

  filter_upwards [frames incMap hi] with l h
  obtain ⟨e,alt,comparison,weil,⟨D⟩⟩ := h
  refine ⟨e,alt,comparison,weil,⟨fun j => Classical.choice
    (rigid_of_biextension _ _ _ _ _ _ _ (D j) (inj j) (hex j) ?_)⟩⟩
  intro x
  obtain ⟨y,hy⟩ := Q484.Mixed.unit_pow_onto l.val l.property.pos x.toMul
  exact ⟨Additive.ofMul y,Additive.toMul.injective hy⟩
#print axioms prescribed_poincare_good_open_scale
end Q484.Height




