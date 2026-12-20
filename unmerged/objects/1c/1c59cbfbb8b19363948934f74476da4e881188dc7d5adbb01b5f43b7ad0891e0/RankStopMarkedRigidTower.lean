import Q484.HeightFull.RankStopMarkedGoodModel
import Q484.HeightFull.MarkedRigidTower
import Q484.HeightFull.MarkedGoodModel
import Q484.HeightFull.RigidAnalyticFrame
import Q484.HeightFull.FiniteKummer
import Q484.HeightFull.GoodLineCanonical
import Q484.HeightFull.CubeMarkedTower
import Q484.HeightFull.MarkedTowerBases
import Q484.HeightFull.StableColumnModel
import Q484.HeightFull.GoodOpenFixed
import Q484.HeightFull.SigmaCube
import Q484.HeightFull.RationalSigmaFrames
import Q484.HeightFull.SigmaInfinite
import Q484.HeightFull.SigmaExtensionDescent
import Q484.HeightFull.SigmaLineComplex
import Q484.HeightFull.SigmaScale
import Q484.HeightFull.OpenImage
import Q484.HeightFull.FrequencyModel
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

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem rankStopMarkedRigidTower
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
    (n : ℤ) (nonzero : n ≠ 0) (mult : ℤ) (hmult : mult ≠ 0)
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
    {bound : ℕ} (kummer : finiteKummerBound W L P bound)
    (quasi : ℤ × ℤ →+ ℂ)
    (sigma : ℂ → ℂ) (periods : SigmaPeriods sigma Λ quasi)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (A Xcoord Ycoord ζ : ℂ → ℂ) (d : SlopeDisc sigma A Xcoord Ycoord ζ ⊤)
    (aff : ∀ t, sigma t ≠ 0 → ∃ he, exp t = Point.some (Xcoord t) (Ycoord t/2) he)
    (zeroes : ∀ z, sigma z = 0 ↔ exp z = 0)
    (log : Point (W.baseChange L) → ℂ)
    (law : ∀ a, exp (log a) = complexPointEmbedding W L a)
    (fund : ∃ D : Set ℂ, IsCompact D ∧ ∀ w, ∃ z ∈ D, ∃ a, w = z + Λ a)
    (value : ∀ j, fieldRows (S j) L → ℂ → ℂ)
    (shift : ∀ j y z, exp z = complexPointEmbedding W L (identify (mapFieldPoints (f j) y)) →
      ∀ a, value j y (z + Λ a) = value j y z *
        Complex.exp (-(quasi a * log (weierstrassBasePoint W L (P j.val.2)))))
    (axis₀ : ∀ j (m : Additive Lˣ), value j (Additive.ofMul (unitPoint K L Unit (fun _ => m) ≫ incl j)) 0 =
      algebraMap L ℂ (m.toMul : L))
    (D : PairIndex I → ℂ → ℂ → ℂ)
    (smooth : ∀ j v, Differentiable ℂ (fun z => D j z v))
    (per : ∀ j z v a, D j (z + Λ a) v = D j z v) (axisD : ∀ j v, D j 0 v = 1)
    (mulValue : ∀ j y x z w, exp z = complexPointEmbedding W L (identify (mapFieldPoints (f j) y)) →
      exp w = complexPointEmbedding W L (identify (mapFieldPoints (f j) x)) →
      value j (y+x) (z+w) = value j y z * value j x w * D j z w)
    (bad : ∀ _ : PairIndex I, Set (Point (W.baseChange L))) (fin : ∀ j, (bad j).Finite)
    (U : PairIndex I → Over (Spec (.of K))) (openIncl : ∀ j, U j ⟶ B) [∀ j, Mono (openIncl j)]
    (localSection : ∀ j, U j ⟶ S j) (section_eq : ∀ j, localSection j ≫ f j = openIncl j)
    (cover : ∀ j a, a ∉ bad j → ∃ u : Over.mk (fieldSpecMap K L) ⟶ U j,
      identify (Additive.ofMul (u ≫ openIncl j)) = a)
    (formulaAt : ∀ j (u : Over.mk (fieldSpecMap K L) ⟶ U j) z,
      identify (Additive.ofMul (u ≫ openIncl j)) ∉ bad j →
      exp z = complexPointEmbedding W L (identify (Additive.ofMul (u ≫ openIncl j))) →
      value j (Additive.ofMul (u ≫ localSection j)) z =
        sigmaInverse sigma z (log (weierstrassBasePoint W L (P j.val.2))))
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
    {X Y Z : Over (Spec (.of RModel))} [GrpObj X] [IsCommMonObj X]
    [GrpObj Y] [IsCommMonObj Y] [GrpObj Z] [IsCommMonObj Z] [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom]
    (π : X ⟶ Z) [IsMonHom π] (pr : I → (Z ⟶ Y)) [∀ s, IsMonHom (pr s)]
    (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr))
    (EModel : PairIndex I → Over Z.left) (zero : ∀ j, Z.left ⟶ (EModel j).left)
    (fullcharts : ∀ j, ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧ GoodLineChart (EModel j) (zero j) U)
    (split : Over.mk π.left ≅ ∏ᶜ fun j => goodLinePunctured (fullcharts j))
    (incR : schemeTorus RModel (PairIndex I) ⟶ X) (t : schemeTorus RModel (PairIndex I) ⟶ Over.mk (𝟙 (Spec (.of RModel))))
    (kerSq : IsPullback incR t π 1)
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
        (Q t) (hQ t) (fun g : M t ≃ₐ[K] M t => smul_extendPoints g R) (basis t) (mult : ℤ))
        (pureRepresentation ((seq t ^ k₁)) (β t)))
    ∀ K₀ : ℝ, (∀ᶠ t in atTop, ModelAt K (M t) k₁ dimC (seq t) ((deg t:ℝ)^((1+θ)/2))
      (k₁ * (labelExponent I + 2) + 1) power c₀ E K₀ C₀ u T A₁ C ⊥ (fun g => orbitGridUnit e (σ t g)) (w ∘ e)) →
    RankStopStable (fun j : PairIndex I => j.val.1) (fun j => j.val.2) (1/(mult:ℂ)) r₀ w H j levels := by
  intro u T A₁ C hT hu₁ huz hepsCount₁
  let πB := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
  let πC := fun j => (complexPointEmbedding W L).comp (πB j)
  let logB := fun j y => log (πB j y)
  let q := fun j : PairIndex I => log (weierstrassBasePoint W L (P j.val.2))
  let frame := fun j => rigidCoeff (logB j) (q j) (value j) sigma
  have lawB : ∀ j y, exp (logB j y) = πC j y := fun j y => law _
  have axis : ∀ j (m : Additive Lˣ), frame j (Additive.ofMul (unitPoint K L Unit (fun _ => m) ≫ incl j)) =
      algebraMap L ℂ (m.toMul : L) := by
    intro j m
    obtain ⟨inc,hinc,_,_,hex,_⟩ := single_kernel_fields W identify (f j) (sections j) (incl j) _ (kernel₁ j) (mul j)
    have hp : πB j (inc m) = 0 := (hex _).mpr ⟨m,rfl⟩
    have hz : exp 0 = πC j (inc m) := by
      rw [map_zero,show πC j (inc m) = complexPointEmbedding W L (πB j (inc m)) from rfl,hp,map_zero]
    have h := rigidCoeff_value periods exp (πC j) exactness (logB j) (lawB j) (q j) (value j) (shift j) (inc m) 0 hz
    rw [periods.axis,mul_one,show inc m = _ from congrArg Additive.ofMul (hinc m)] at h
    exact h.trans (axis₀ j m)
  have formula : ∀ j (u : Over.mk (fieldSpecMap K L) ⟶ U j),
      identify (Additive.ofMul (u ≫ openIncl j)) ∉ bad j →
      frame j (Additive.ofMul (u ≫ localSection j)) = 1 := by
    intro j u hgood
    let y := Additive.ofMul (u ≫ localSection j)
    have hz : exp (logB j y) = complexPointEmbedding W L (identify (Additive.ofMul (u ≫ openIncl j))) := by
      rw [lawB]
      change complexPointEmbedding W L (identify (Additive.ofMul ((u ≫ localSection j) ≫ f j))) = _
      rw [Category.assoc,section_eq]
    change value j y (logB j y) / sigmaInverse sigma (logB j y) (q j) = 1
    rw [show value j y (logB j y) = sigmaInverse sigma (logB j y) (q j) from formulaAt j u _ hgood hz]
    exact div_self (div_ne_zero (mul_ne_zero (periods.nz _) (periods.nz _)) (periods.nz _))
  exact rankStopMarkedGoodModel W exp Λ hexp hinj exactness G B f arrow v sq identify hb₀ R n nonzero mult hmult P
    incl sections kernel₁ mul proj kummer quasi sigma periods h₁ h₂ h₃ A Xcoord Ycoord ζ d
    aff zeroes log law frame axis 0 (fun j => rigidCoeff_cube periods fund exp (πC j) exactness
      (logB j) (lawB j) (q j) (value j) (shift j) (D j) (smooth j) (per j) (axisD j) (mulValue j) 0)
    bad fin U openIncl localSection section_eq cover formula oriented r₀ w hw₀ hb stop ground c kernel hc
    s hs π pr fan EModel zero fullcharts split incR t kerSq hu e₀ d₀ hpp hcc finite etale hr p hp e hdim ha₀ ht ht1 hc₀ z
    targets data ext flux seed power E c₁ C₀ epsCount hepsCount hz₁ hE hconst hzc hC₀
    u T A₁ C hT hu₁ huz hepsCount₁

#print axioms rankStopMarkedRigidTower
end Q484.Height
