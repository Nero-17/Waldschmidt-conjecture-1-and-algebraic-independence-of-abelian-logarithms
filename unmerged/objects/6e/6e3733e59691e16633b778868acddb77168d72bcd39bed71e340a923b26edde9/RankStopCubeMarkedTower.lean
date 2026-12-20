import Q484.HeightFull.MarkedTowerBases
import Q484.HeightFull.RankStopStableColumnModel
import Q484.HeightFull.GoodOpenFixed
import Q484.HeightFull.SigmaCube
import Q484.HeightFull.RationalSigmaFrames
import Q484.HeightFull.SigmaInfinite
import Q484.HeightFull.SigmaExtensionDescent
import Q484.HeightFull.SigmaLineComplex
import Q484.HeightFull.SigmaScale
import Q484.HeightFull.OpenImage
import Q484.HeightFull.RankStopFrequencyModel
import Q484.HeightFull.SigmaExtensionSection
import Q484.HeightFull.SigmaCurve
import Q484.HeightFull.SigmaExtensionIso
open Q484.HeightGrid
open NumberField IsLocalRing
open CategoryTheory.Limits
open Filter Q484.Criterion
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Height.IntegralTorus Q484.Main Q484.Signed Q484.Scales Q484.Division IntermediateField
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

open Q484.CompareFull Q484.TraceComplex Q484.OnePlaceFull Q484.QuantTheta Q484.MovingCompare Q484.General Q484.Perimeter Q484.TraceNext Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.Tensor Q484.Spectral Q484.Smooth Q484.Corners Q484.Compression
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

private def cubeTowerJ : Matrix (Fin 2) (Fin 2) ℤ := !![0,-1;1,0]
private theorem cubeTowerJ_skew : ∀ i j, cubeTowerJ i j = -cubeTowerJ j i := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [cubeTowerJ]
private theorem cubeTowerJ_unit : IsUnit cubeTowerJ.det := by norm_num [cubeTowerJ,Matrix.det_fin_two]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem rankStopCubeMarkedTower
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ (Point (W.baseChange L)))
    (hb₀ : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) y, identify (g • y) = g • identify y)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (n : ℤ) (nonzero : n ≠ 0) (m : ℤ) (hm : m ≠ 0)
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
    (q₀ : Nat.Primes → ℕ → I → Point (W.baseChange L))
    (start₀ : ∀ l i, l.val • q₀ l 0 i = weierstrassBasePoint W L (P i))
    (step₀ : ∀ l m i, l.val • q₀ l (m+1) i = q₀ l m i)
    (index₀ : 0 < (adelicKummerMap W L P q₀ start₀ step₀).range.index)

    (quasi : ℤ × ℤ →+ ℂ)
    (sigma : ℂ → ℂ) (periods : SigmaPeriods sigma Λ quasi)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (A Xcoord Ycoord ζ : ℂ → ℂ) (d : SlopeDisc sigma A Xcoord Ycoord ζ ⊤)
    (aff : ∀ t, sigma t ≠ 0 → ∃ he, exp t = Point.some (Xcoord t) (Ycoord t/2) he)
    (zeroes : ∀ z, sigma z = 0 ↔ exp z = 0)
    (log : Point (W.baseChange L) → ℂ)
    (law : ∀ a, exp (log a) = complexPointEmbedding W L a)
    (frame : ∀ j, fieldRows (S j) L → ℂ)
    (axis : ∀ j (m : Additive Lˣ), frame j (Additive.ofMul (unitPoint K L Unit (fun _ => m) ≫ incl j)) =
      algebraMap L ℂ (m.toMul : L))
    (quadratic : ℂ)
    (product : ∀ j y z, frame j (y+z) = frame j y * frame j z *
      cubeValue (sigmaLead (thetaRigid quadratic sigma)) (log (identify (mapFieldPoints (f j) y)))
        (log (identify (mapFieldPoints (f j) z))) (log (weierstrassBasePoint W L (P j.val.2))))
    (bad : ∀ _ : PairIndex I, Set (Point (W.baseChange L))) (fin : ∀ j, (bad j).Finite)
    (U : PairIndex I → Over (Spec (.of K))) (openIncl : ∀ j, U j ⟶ B) [∀ j, Mono (openIncl j)]
    (localSection : ∀ j, U j ⟶ S j) (section_eq : ∀ j, localSection j ≫ f j = openIncl j)
    (cover : ∀ j a, a ∉ bad j → ∃ u : Over.mk (fieldSpecMap K L) ⟶ U j,
      identify (Additive.ofMul (u ≫ openIncl j)) = a)
    (formula : ∀ j (u : Over.mk (fieldSpecMap K L) ⟶ U j),
      identify (Additive.ofMul (u ≫ openIncl j)) ∉ bad j →
      frame j (Additive.ofMul (u ≫ localSection j)) = 1)
    (oriented : Λ (1,0) * quasi (0,1) - Λ (0,1) * quasi (1,0) =
      2 * Real.pi * Complex.I) 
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
    [Algebra RModel K]
    (hu : ∀ x : 𝓞 K, algebraMap RModel K (algebraMap (𝓞 K) RModel x) = (x : K))
    (e₀ : G ≅ (Over.pullback (goodOpenSpec RModel K)).obj X) [IsMonHom e₀.hom]
    (d₀ : B ≅ (Over.pullback (goodOpenSpec RModel K)).obj Y) [IsMonHom d₀.hom]
    (hpp : ∀ j : I, (arrow ≫ Pi.π (fun _ : I => B) j) ≫ d₀.hom =
      e₀.hom ≫ (Over.pullback (goodOpenSpec RModel K)).map (π ≫ pr j))
    (hcc : c ≫ e₀.hom = torusLift RModel K (PairIndex I) ≫
      (Over.pullback (goodOpenSpec RModel K)).map incR)
    (finite : ∀ N : ℕ, N ≠ 0 → IsFinite (modelMultiply Y N).left)
    (etale : ∀ N : ℕ, N ≠ 0 →
      Etale (modelMultiply ((Over.pullback (invertMultiply RModel N)).obj Y) N).left)
    (hr : 0 < r₀) (p : ℕ) (hp : p.Prime)
    {dimC : ℕ} (e : Fin dimC ≃ Col I (PairIndex I)) (hdim : 0 < dimC)
    (ha₀ : 1 / (b : ℝ) ≤ exponent dimC (2*r₀))
    {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1)
    {c₀ : ℕ} (hc₀ : 0 < c₀) (z : ℝ)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (power : ℕ) (E c₁ C₀ : ℝ)
    (epsCount : ℝ) (hepsCount : 0 < epsCount) (hz₁ : 41 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E)
    (hconst : ((2*(2*r₀+65):ℕ):ℝ) ≤ c₁) (hzc : 10*c₁ ≤ z) (hC₀ : 0 ≤ C₀)
    : ∀ (u T A₁ C : ℝ) (hT : 49 ≤ T) (hu₁ : 45 ≤ u) (huz : u+1+2 ≤ z)
    (hepsCount₁ : epsCount ≤ 1/2),
    let k₁ := 2*r₀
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
    let forms := fun t => stageForms (symmetryForms (Col I (PairIndex I)) (2*r₀))
      (pureCoordinates (2*r₀) w) (H t) (stageError d (levels t)) (j t)
    ∃ (seq q : ℕ → ℕ) (_ : PaperScale seq deg) (nz : ∀ t, NeZero (seq t ^ k₁))
      (hq : ∀ t, q t ∣ (seq t ^ k₁)) (hd : ∀ t, ∀ l : ↥(pool t), l.val ∣ (seq t ^ k₁)),
    letI := nz
    (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
      ConditionedAt base (pureCoordinates (2*r₀) w) (forms t) (pool t) p k₁
        (stageSize d (levels t) (j t)) (q t)) ∧
    ∃ (fields : ℕ → IntermediateField K L)
      (fin : ∀ t, FiniteDimensional K (fields t))
      (normal : ∀ t, Normal K (fields t)),
    (∀ t, ground ≤ fields t ∧ IsColumnComposite G B (seq t ^ k₁) R ground (fields t)) ∧
    let M := fun t => ↥(fields t)
    letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
    letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
    letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
    (∀ᶠ t in atTop, (Module.finrank ℚ (M t) : ℝ) + Q484.Division.rootDiscr (M t) ≤
      (seq t : ℝ) ^ (k₁ * (labelExponent I + 2) + 1)) ∧
    (∀ t, Function.Surjective (torsionProjection (seq t ^ k₁) (towerPoints K (M t) L G))) ∧
    (∀ t, Function.Surjective (torsionProjection (seq t ^ k₁) (towerPoints K (M t) L B))) ∧
    (∃ Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))),
      ∀ t, (seq t ^ k₁) • Q t = restrictPoints G (fieldPointArrow K (M t)) R) ∧
    let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
      (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
    let i := realizedInjection π incMap hex φ
    let p := realizedProjection π φ
    (∃ (β : ∀ t, killedBy ((seq t ^ k₁)) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod ((seq t ^ k₁)) × ZMod ((seq t ^ k₁)))
      (basis : ∀ t, killedBy ((seq t ^ k₁)) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I ((seq t ^ k₁))),
      (∀ t z, β t z = algebraicBettiBasis W L exp Λ hexp hinj exactness (seq t ^ k₁) (NeZero.ne _) (ha _ (NeZero.ne _))
        (centerRestrict (seq t ^ k₁) identify (torsionProjection (seq t ^ k₁) (towerPoints K (M t) L B) z))) ∧
      (∀ t z, (basis t z).1 = coordinateKilledBy (seq t ^ k₁) I
        (algebraicBettiBasis W L exp Λ hexp hinj exactness (seq t ^ k₁) (NeZero.ne _) (ha _ (NeZero.ne _)))
        (torsionProjection (seq t ^ k₁) p (torsionProjection (seq t ^ k₁) (towerPoints K (M t) L G) z)))
      ∧ (∀ t z w, torsionProjection (seq t ^ k₁) (towerPoints K (M t) L G) z =
          torsionProjection (seq t ^ k₁) i w →
        (basis t z).2 = coordinateKilledBy (seq t ^ k₁) (PairIndex I)
          (canonicalBettiRoot L (seq t ^ k₁) (NeZero.ne _)) w)) ∧
    ∀ (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
      (hQ : ∀ t, (seq t ^ k₁) • Q t = restrictPoints G (fieldPointArrow K (M t)) R)
      (β : ∀ t, killedBy ((seq t ^ k₁)) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod ((seq t ^ k₁)) × ZMod ((seq t ^ k₁)))
      (basis : ∀ t, killedBy ((seq t ^ k₁)) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I ((seq t ^ k₁)))
      (hbetti : ∀ t z, (basis t z).1 = coordinateKilledBy (seq t ^ k₁) I
        (algebraicBettiBasis W L exp Λ hexp hinj exactness (seq t ^ k₁) (NeZero.ne _) (ha _ (NeZero.ne _)))
        (torsionProjection (seq t ^ k₁) p (torsionProjection (seq t ^ k₁) (towerPoints K (M t) L G) z)))
      (ktor : ∀ t z w, torsionProjection (seq t ^ k₁) (towerPoints K (M t) L G) z =
          torsionProjection (seq t ^ k₁) i w →
        (basis t z).2 = coordinateKilledBy (seq t ^ k₁) (PairIndex I)
          (canonicalBettiRoot L (seq t ^ k₁) (NeZero.ne _)) w),
    let σ := fun t => 
      (columnProduct (scaledColumnLinear ((seq t ^ k₁)) (restrictPoints G (fieldPointArrow K (M t)) R)
        (Q t) (hQ t) (fun g : M t ≃ₐ[K] M t => smul_extendPoints g R) (basis t) m)
        (pureRepresentation ((seq t ^ k₁)) (β t)))
    ∀ K₀ : ℝ, (∀ᶠ t in atTop, ModelAt K (M t) k₁ dimC (seq t) ((deg t:ℝ)^((1+θ)/2))
      (k₁ * (labelExponent I + 2) + 1) power c₀ E K₀ C₀ u T A₁ C ⊥ (fun g => orbitGridUnit e (σ t g)) (w ∘ e)) →
    RankStopStable (fun j : PairIndex I => j.val.1) (fun j => j.val.2) (1/(m:ℂ)) r₀ w H j levels := by
  intro u T A₁ C hT hu₁ huz hepsCount₁
  intro k₁
  let g := e₀.hom.left ≫ pullback.fst X.hom (goodOpenSpec RModel K)
  let hg := goodOpenFixed_over hu e₀
  let compare := goodOpenFixed (Ω := L) s hu π pr incR c
    (fun j => arrow ≫ Pi.π (fun _ : I => B) j) e₀ d₀ hpp hcc
  let witness := fun j => SigmaExtension.line_scheme_section (f j) (openIncl j) (localSection j)
    (section_eq j) identify (bad j) (cover j)
  let sec := fun j => Classical.choose (witness j)
  let spec := fun j => Classical.choose_spec (witness j)
  let hi := markedDivisionTower_open_of_index W L P q₀ start₀ step₀ index₀
    (divisionOfPeriods W exp Λ hexp hinj exactness)
  let hf := rational_sigma_frames W exp Λ hexp hinj exactness B f identify hb₀ P
    incl sections kernel₁ mul quasi sigma periods h₁ h₂ h₃ A Xcoord Ycoord ζ d
    aff zeroes log law frame axis (by
      intro j y z
      rw [product,cubeValue_sigma periods]) bad fin sec (fun j => (spec j).1)
    (by
      intro l σ j a ha hb
      apply (spec j).2.1 σ.val a (σ • a) ha hb
      apply identify.injective
      change identify (σ • identify.symm a) = identify (identify.symm (σ • a))
      rw [hb₀ l σ,identify.apply_symm_apply,identify.apply_symm_apply])
    (by
      intro j a ha
      obtain ⟨u,hu⟩ := (spec j).2.2 a ha
      have he : sec j a = Additive.ofMul (u ≫ localSection j) := Additive.toMul.injective hu
      rw [he]
      apply formula j u
      have hbase : identify (mapFieldPoints (L := L) (f j) (sec j a)) = a := (spec j).1 a ha
      rw [he] at hbase
      change identify (Additive.ofMul ((u ≫ localSection j) ≫ f j)) = a at hbase
      rw [Category.assoc,section_eq] at hbase
      rwa [hbase])
    oriented
  have out := rankStopFrequencyModel W exp Λ hexp hinj exactness G B
    f arrow v sq identify hb₀ R n nonzero m hm cubeTowerJ cubeTowerJ_skew cubeTowerJ_unit P
    incl sections kernel₁ mul proj hi hf r₀ w hw₀ hb stop ground c kernel hc s hs
    π pr fan EModel MModel zero hz i complement lp lf charts incR t kerSq g hg finite etale compare
    (show 2 ≤ 2*r₀ by omega) p hp (exponent dimC (2*r₀)) (by unfold exponent; positivity) ha₀

  obtain ⟨incMap,hex,hinc,rest⟩ := out
  refine ⟨incMap,hex,hinc,?_⟩
  intro ha dim H levels base pool deg forms
  obtain ⟨seq,q,scale,nz,hq,hd,hsel,_,fieldC,fields,fin,normal,groundLe,cost,ontoG,ontoB,Qexists,stable⟩ := rest
  refine ⟨seq,q,scale,nz,hq,hd,hsel,fields,fin,normal,groundLe,?_,ontoG,ontoB,Qexists,?_⟩
  · have grow : Tendsto (fun t => (seq t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp scale.m_top
    filter_upwards [cost, grow.eventually (eventually_ge_atTop fieldC)] with t bound large
    rw [pow_succ,mul_comm]
    exact bound.trans (mul_le_mul_of_nonneg_right large (by positivity))
  let e₁ := k₁ * (labelExponent I + 2) + 1
  intro π₀ φ₀ i₀ p₀
  constructor
  · letI : ∀ t, NeZero (seq t ^ k₁) := nz
    choose β basis hβ hbetti ktor using fun t => marked_tower_bases W exp Λ hexp hinj exactness G B f arrow v sq
      identify incl sections kernel₁ mul incMap hex hinc (M := ↥(fields t)) (seq t ^ k₁) (ontoG t) (ontoB t)
    exact ⟨β,basis,hβ,hbetti,ktor⟩
  intro Q hQ β basis hbetti ktor σ K₀ models
  have rules := stable Q hQ β basis hbetti ktor
  have hsigned : -cubeTowerJ 0 1 = 1 := by norm_num [cubeTowerJ]
  have hscale : (((-cubeTowerJ 0 1 : ℤ) : ℂ)/m) = 1/(m:ℂ) := by rw [hsigned, Int.cast_one]
  rw [hscale] at rules
  letI : ∀ t, FiniteDimensional K (fields t) := fin
  letI : ∀ t, Normal K (fields t) := normal
  letI : ∀ t, NumberField (fields t) := fun t => towerNumberField K (fields t)
  letI : ∀ t, IsGalois K (fields t) := fun t => towerGalois K (fields t)
  letI : ∀ t, Fintype (fields t ≃ₐ[K] fields t) := fun t => Fintype.ofFinite _
  letI : ∀ t, NeZero (seq t ^ (2*r₀)) := nz
  letI : ∀ t, ∀ l : ↥(pool t), Fact l.val.Prime := fun t l => ⟨(Finset.mem_filter.mp l.property).2⟩
  exact rankStopStableColumnModel ht ht1 scale hr e hdim w e₁ hc₀ z targets data ext flux seed power E c₁ K₀ C₀
    epsCount hepsCount hz₁ hE hconst hzc hC₀ u T A₁ C hT hu₁ huz hw₀ hb hepsCount₁ stop
    (L := K) (K := fun t => ↥(fields t)) base pool hq hd hsel σ _ _ (1/(m:ℂ)) rules models

#print axioms rankStopCubeMarkedTower
end Q484.Height
