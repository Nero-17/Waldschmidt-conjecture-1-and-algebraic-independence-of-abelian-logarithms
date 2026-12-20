import Q484.HeightFull.SectionEndStopping
import Q484.HeightFull.FramedEndStopping
import Q484.HeightFull.GoodLineFrame
import Q484.HeightFull.FiniteKummerEnd
import Q484.HeightFull.TwistValue
import Q484.HeightFull.CyclotomicMarkedModel
import Q484.HeightFull.GoodLineMul
import Q484.HeightFull.GoodMarkedCDModel
import Q484.HeightFull.GoodLineMarked
import Q484.HeightFull.FiniteKummerCD
import Q484.HeightFull.UntwistedLineModel
import Q484.HeightFull.MarkedLineModel
import Q484.HeightFull.TwistMarkedPlaces
import Q484.SignedFull.ScaledChoice
open IsDedekindDomain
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
theorem affine_end_stopping {p : ℕ} [Fact p.Prime] {Cp : Type} [NormedField Cp] [IsUltrametricDist Cp]
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ (Point (W.baseChange L)))
    (hb₀ : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) y, identify (g • y) = g • identify y)
    (P : I → W.Point)
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (pk : I → (Over.mk (𝟙 (Spec (.of K))) ⟶ B))
    (basePoint : ∀ i, identify (Additive.ofMul (fieldPointArrow K L ≫ pk i)) = weierstrassBasePoint W L (P i))
    (quasi : ℤ × ℤ →+ ℂ)
    (sigma : ℂ → ℂ) (periods : SigmaPeriods sigma Λ quasi)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (A Xcoord Ycoord ζ : ℂ → ℂ) (d : SlopeDisc sigma A Xcoord Ycoord ζ ⊤)
    (aff : ∀ t, sigma t ≠ 0 → ∃ he, exp t = Point.some (Xcoord t) (Ycoord t/2) he)
    (zeroes : ∀ z, sigma z = 0 ↔ exp z = 0)
    (log : Point (W.baseChange L) → ℂ)
    (law : ∀ a, exp (log a) = complexPointEmbedding W L a)
    (span : ∀ z : ℂ, ∃ a b : ℝ, z = a * Λ (1,0) + b * Λ (0,1))
    {Cplx : PairIndex I → Type} [∀ j, AddCommGroup (Cplx j)]
    (embed : ∀ j, fieldRows (S j) L →+ Cplx j)
    (baseC : ∀ j, Cplx j →+ Point ((W.baseChange L).baseChange ℂ))
    (ontoC : ∀ j, Function.Surjective (baseC j))
    (compat : ∀ j y, baseC j (embed j y) = complexPointEmbedding W L (identify (mapFieldPoints (f j) y)))
    (value : ∀ j, Cplx j → ℂ → ℂ)
    (unit : ∀ j, value j 0 0 = 1)
    (nz : ∀ j y z, exp z = baseC j y → value j y z ≠ 0)
    (shift : ∀ j y z, exp z = baseC j y →
      ∀ a, value j y (z + Λ a) = value j y z *
        Complex.exp (-(quasi a * log (weierstrassBasePoint W L (P j.val.2)))))
    (axis₀ : ∀ j (m : Additive Lˣ), value j (embed j (Additive.ofMul (unitPoint K L Unit (fun _ => m) ≫ incl j))) 0 =
      algebraMap L ℂ (m.toMul : L))
    (D : PairIndex I → ℂ → ℂ → ℂ)
    (smooth : ∀ j v, Differentiable ℂ (fun z => D j z v))
    (mulValue : ∀ j y x z w, exp z = baseC j y → exp w = baseC j x →
      value j (y+x) (z+w) = value j y z * value j x w * D j z w)
    (bad : ∀ _ : PairIndex I, Set (Point (W.baseChange L))) (fin : ∀ j, (bad j).Finite)
    (U : PairIndex I → Over (Spec (.of K))) (openIncl : ∀ j, U j ⟶ B) [∀ j, Mono (openIncl j)]
    (localSection : ∀ j, U j ⟶ S j) (section_eq : ∀ j, localSection j ≫ f j = openIncl j)
    (cover : ∀ j a, a ∉ bad j → ∃ u : Over.mk (fieldSpecMap K L) ⟶ U j,
      identify (Additive.ofMul (u ≫ openIncl j)) = a)
    (formulaAt : ∀ j (u : Over.mk (fieldSpecMap K L) ⟶ U j) z,
      exp z = complexPointEmbedding W L (identify (Additive.ofMul (u ≫ openIncl j))) →
      value j (embed j (Additive.ofMul (u ≫ localSection j))) z =
        sigmaInverse sigma z (log (weierstrassBasePoint W L (P j.val.2))))
    (oriented : Λ (1,0) * quasi (0,1) - Λ (0,1) * quasi (1,0) =
      2 * Real.pi * Complex.I) 
    (r₀ : ℕ) {b : ℕ} (hb : 0 < b)
    [Algebra.IsAlgebraic K L] [IsGalois K L]
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]
    (prodVar curve : AbelianVariety K) [AlgebraicGeometry.IsIntegral prodVar.variety.left]
    (prodMark : prodVar.points)
    (prodCoord : prodVar.pointsOver L ≃+ (I → curve.pointsOver L))
    (factors : I → (prodVar.variety ⟶ curve.variety)) (singles : I → (curve.variety ⟶ prodVar.variety))
    (factorEq : ∀ (x : prodVar.pointsOver L) i, (prodCoord x i).toMul = x.toMul ≫ factors i)
    (singleEq : ∀ i (y : curve.pointsOver L), (prodCoord.symm (Pi.single i y)).toMul = y.toMul ≫ singles i)
    (curvePoint : curve.pointsOver L ≃+ Point (W.baseChange L))
    (galois : ∀ g : L ≃ₐ[K] L, ∀ y, curvePoint (g • y) =
      Point.map (W' := W) g.toAlgHom (curvePoint y))
    (prodBase : ∀ i, curvePoint (prodCoord (prodVar.extend L prodMark) i) = weierstrassBasePoint W L (P i))
    (ind : markedEndIndependent curve (prodCoord (prodVar.extend L prodMark)))
    (cd : CD17 prodVar prodMark L)
    (ground : IntermediateField K L) [FiniteDimensional K ground]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ s, IsMonHom (Pi.π (fun _ : I => B) s)]
    {RModel : Type} [CommRing RModel]
    (s : 𝓞 K) (hs : s ≠ 0) [Algebra (𝓞 K) RModel] [IsLocalization.Away s RModel]
    {X Y Z : Over (Spec (.of RModel))} [GrpObj X] [IsCommMonObj X]
    [GrpObj Y] [IsCommMonObj Y] [GrpObj Z] [IsCommMonObj Z] [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom]
    (π : X ⟶ Z) [IsMonHom π] (pr : I → (Z ⟶ Y)) [∀ s, IsMonHom (pr s)]
    (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr))
    (EModel : PairIndex I → Over Z.left) (zero : ∀ j, Z.left ⟶ (EModel j).left)
    (fullcharts : ∀ j, ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧ GoodLineChart (EModel j) (zero j) U)
    (split : Over.mk π.left ≅ ∏ᶜ fun j => goodLinePunctured (fullcharts j))
    (rigid : ∀ j, schemeTorus RModel Unit ≅ pullback
      (lineProjection Z (goodLinePunctured (fullcharts j))) (1 : Over.mk (𝟙 _) ⟶ Z))
    [Algebra RModel K]
    (hu : ∀ x : 𝓞 K, algebraMap RModel K (algebraMap (𝓞 K) RModel x) = (x : K))
    (e₀ : G ≅ (Over.pullback (goodOpenSpec RModel K)).obj X) [IsMonHom e₀.hom]
    (d₀ : B ≅ (Over.pullback (goodOpenSpec RModel K)).obj Y) [IsMonHom d₀.hom]
    (lineMap : ∀ j, (Over.pullback (goodOpenSpec RModel K)).obj (lineFactor Z (goodLinePunctured (fullcharts j))) ⟶ S j)
    (lineSquare : ∀ j, IsPullback ((Over.pullback (goodOpenSpec RModel K)).map (lineProjection Z (goodLinePunctured (fullcharts j)))) (lineMap j)
      ((Over.pullback (goodOpenSpec RModel K)).map (pr j.val.1) ≫ d₀.inv) (f j))
    (lineProj : ∀ j, e₀.hom ≫ (Over.pullback (goodOpenSpec RModel K)).map (lineComponent π
      (split.hom ≫ Pi.π (fun k => goodLinePunctured (fullcharts k)) j)) ≫ lineMap j = v ≫ Pi.π S j)
    (lineAxis : ∀ j, torusLift RModel K Unit ≫ (Over.pullback (goodOpenSpec RModel K)).map (goodLineAxis (rigid j)) ≫ lineMap j = incl j)
    (finite : ∀ N : ℕ, N ≠ 0 → IsFinite (modelMultiply Y N).left)
    (etale : ∀ N : ℕ, N ≠ 0 →
      Etale (modelMultiply ((Over.pullback (invertMultiply RModel N)).obj Y) N).left)
    (hr : 0 < r₀)
    {dimC : ℕ} (e : Fin dimC ≃ Col I (PairIndex I)) (hdim : 0 < dimC)
    (ha₀ : 1 / (b : ℝ) ≤ exponent dimC (2*r₀))
    {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1)
    {c₀ : ℕ} (hc₀ : 0 < c₀) (z : ℝ)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (power : ℕ) (E c₁ K₀ C₀ : ℝ)
    (epsCount : ℝ) (hepsCount : 0 < epsCount) (hz₁ : 41 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E)
    (hconst : ((2*(2*r₀+65):ℕ):ℝ) ≤ c₁) (hzc : 10*c₁ ≤ z) (hC₀ : 0 ≤ C₀)
    (u T A₁ C : ℝ) (hT : 49 ≤ T) (hu₁ : 45 ≤ u) (huz : u+1+2 ≤ z)
    (roots : ∀ x : L, x ^ twistOrder p = 1 → ∃ y : K, algebraMap K L y = x)
    (embL : L →+* Cp) (localMap : ℚ_[p] →+* Cp)
    (smallS dRatio Θ tq : (PairIndex I) → ℚ_[p]) (hsq : ∀ j, smallS j ≠ 0) (hΘ : ∀ j, Θ j ≠ 0)
    (small : ∀ j, ‖tq j‖ ≤ twistRadius p)
    (normUnit : ∀ j, ‖dRatio j / Θ j‖ = 1)
    (xK yK : I → K) (affK : ∀ i, ∃ h, P i = Point.some (xK i) (yK i) h)
    (dK : PairIndex I → Kˣ)
    (sval : ∀ j, embL (algebraMap K L (-xK j.val.2 / yK j.val.2)) = localMap (smallS j))
    (dval : ∀ j, embL (algebraMap K L (dK j : K)) = localMap (dRatio j))
    (sectionPoint : ∀ j, Over.mk (𝟙 (Spec (.of K))) ⟶ U j)
    (openPoint : ∀ j, sectionPoint j ≫ openIncl j = pk j.val.1)
    (hv : markedPlace (embL.comp (algebraMap K L)) ≠ ⊥)
    (hepsCount₁ : epsCount ≤ 1/2) :
    (∀ i, algebraMap L ℂ (algebraMap K L (-xK i / yK i)) =
      -2 * Xcoord (log (weierstrassBasePoint W L (P i))) / Ycoord (log (weierstrassBasePoint W L (P i)))) ∧
    ∃ coord : ∀ j, fieldRows (S j) L → L,
    (∀ j (x : fieldRows (S j) L) (t : Lˣ),
      coord j (x + Additive.ofMul (unitPoint K L Unit (fun _ => Additive.ofMul t) ≫ incl j)) =
        coord j x * (t : L)) ∧
    (∀ j (x : fieldRows (S j) L), (¬ ∃ u : Over.mk (fieldSpecMap K L) ⟶ U j,
      x.toMul ≫ f j = u ≫ openIncl j) → coord j x = 0) ∧
    (∀ j (u : Over.mk (fieldSpecMap K L) ⟶ U j),
      coord j (Additive.ofMul (u ≫ localSection j)) = algebraMap K L (-xK j.val.2 / yK j.val.2)) ∧
    (∀ j (x : fieldRows (S j) L) (u : Over.mk (fieldSpecMap K L) ⟶ U j) z,
       x.toMul ≫ f j = u ≫ openIncl j →
       exp z = complexPointEmbedding W L (identify (Additive.ofMul (u ≫ openIncl j))) →
       algebraMap L ℂ (coord j x) * sigmaInverse sigma z (log (weierstrassBasePoint W L (P j.val.2))) =
         algebraMap L ℂ (algebraMap K L (-xK j.val.2 / yK j.val.2)) * value j (embed j x) z) ∧
    ∃ logp : ℚ_[p] → ℚ_[p], logp p = 0 ∧
      (∀ x y : ℚ_[p], x ≠ 0 → y ≠ 0 → logp (x*y) = logp x + logp y) ∧
      (∀ y : ℚ_[p], ‖y‖ ≤ twistRadius p → logp (NormedSpace.exp y) = y) ∧
    ∃ rad : ℝ, (∀ j, ‖logp (dRatio j / Θ j) + tq j‖ < rad) ∧
      rad < (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) ∧
    ∃ Rstar : schemePoints G (Over.mk (𝟙 (Spec (.of K)))),
    ((fun k => identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) k)
      (restrictPoints G (fieldPointArrow K L) Rstar))) =
      fun j => weierstrassBasePoint W L (P j)) ∧
    (∀ (M : Type) [Field M] [NumberField M] [Algebra K M] [FiniteDimensional K M]
        [Algebra M L] [IsScalarTower K M L],
      ∃ σ : ↥(primesOverFinset (markedPlace (embL.comp (algebraMap K L))) (𝓞 M)) → L →+* Cp,
      (∀ place (a : K), σ place (algebraMap K L a) = embL (algebraMap K L a)) ∧
      (∀ place, markedPlace ((σ place).comp (algebraMap M L)) = place.val) ∧
      ∀ place j, σ place (coord j (mapFieldPoints (v ≫ Pi.π S j) (restrictPoints G (fieldPointArrow K L) Rstar))) /
          localMap (smallS j * Θ j * NormedSpace.exp (-tq j)) =
          localMap (NormedSpace.exp (logp (dRatio j / Θ j) + tq j))) ∧
    ∀ a : PairIndex I → ℤ,
    let zC := fun i => log (weierstrassBasePoint W L (P i))
    let sC := fun i => -2 * Xcoord (zC i) / Ycoord (zC i)
    let row := fun j : PairIndex I => j.val.1
    let col := fun j : PairIndex I => j.val.2
    let V := fun j : PairIndex I => value j (embed j (mapFieldPoints (v ≫ Pi.π S j)
      (restrictPoints G (fieldPointArrow K L) Rstar))) (zC (row j))
    let tC := fun i => ζ (zC i) - 1 / sC i
    let gamma := fun j => twistLiftGamma row tC (zC ∘ col) V j + a j * twistTau
    let Ω := twistPeriods Λ quasi
    let bC := twistLiftColumns zC tC
    let w := twistStoppedVector row col 1 Ω bC gamma 0
    (∀ i, tC i - ζ (zC i) = -(1 / sC i)) ∧
    (∀ j, Complex.exp (gamma j - tC (row j) * zC (col j)) = V j) ∧
    twistComparison Ω row bC (ζ ∘ (zC ∘ col)) (zC ∘ col) gamma twistTau (twistV Ω bC) (-gamma) Ω.adjugate Ω.adjugate ∧
    w .scalar ≠ 0 ∧ (∀ j, w (.center j) = gamma j) ∧
    let dcol := Fintype.card (MarkWord I (PairIndex I) (2*r₀))
    ∃ j : ℕ → ℕ, Tendsto (fun t => stageSize dcol (level b dcol t) (j t)) atTop atTop ∧
      (∀ᶠ t in atTop, markStopped r₀ dcol w (cutoff b t) (level b dcol t) (j t)) ∧
      (∀ᶠ t : ℕ in atTop, ∀ i < j t,
        cutoff b t i ≤ ((2^((stageSize dcol (level b dcol t) (j t))^4) : ℕ) : ℤ) ∧
        stageError dcol (level b dcol t) i ≤ ((2:ℝ)^(2*(stageSize dcol (level b dcol t) (j t))^5))⁻¹) ∧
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
    (∀ t, ground ≤ fields t) ∧
    let M := fun t => ↥(fields t)
    letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
    letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
    letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
    (∀ᶠ t in atTop, (Module.finrank ℚ (M t) : ℝ) + Q484.Division.rootDiscr (M t) ≤
      (seq t : ℝ) ^ (k₁ * (labelExponent I + 2) + 1)) ∧
    (∀ t, Function.Surjective (torsionProjection (seq t ^ k₁) (towerPoints K (M t) L G))) ∧
    (∀ t, Function.Surjective (torsionProjection (seq t ^ k₁) (towerPoints K (M t) L B))) ∧
    (∃ Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))),
      ∀ t, (seq t ^ k₁) • Q t = restrictPoints G (fieldPointArrow K (M t)) Rstar) ∧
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
      (hQ : ∀ t, (seq t ^ k₁) • Q t = restrictPoints G (fieldPointArrow K (M t)) Rstar)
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
      (columnProduct (columnLinear ((seq t ^ k₁)) (restrictPoints G (fieldPointArrow K (M t)) Rstar)
        (Q t) (hQ t) (fun g : M t ≃ₐ[K] M t => smul_extendPoints g Rstar) (basis t))
        (pureRepresentation ((seq t ^ k₁)) (β t)))
    (∀ᶠ t in atTop, ModelAt K (M t) k₁ dimC (seq t) ((deg t:ℝ)^((1+θ)/2))
      (k₁ * (labelExponent I + 2) + 1) power c₀ E K₀ C₀ u T A₁ C ⊥ (fun g => orbitGridUnit e (σ t g)) (w ∘ e)) →
    MarkStable (fun j : PairIndex I => j.val.1) (fun j => j.val.2) 1 1 r₀ w H j levels := by
  have complexParam (i : I) : algebraMap L ℂ (algebraMap K L (-xK i / yK i)) =
      -2 * Xcoord (log (weierstrassBasePoint W L (P i))) / Ycoord (log (weierstrassBasePoint W L (P i))) := by
    let z := log (weierstrassBasePoint W L (P i))
    have hz : exp z = complexPointEmbedding W L (weierstrassBasePoint W L (P i)) := law _
    obtain ⟨hn,hi⟩ := affK i
    rw [hi] at hz
    have nzs : sigma z ≠ 0 := by
      intro h
      have eq := hz.symm.trans ((zeroes z).mp h)
      have b := congrArg (fun P : Point ((W.baseChange L).baseChange ℂ) =>
        match P with | .zero => False | .some _ _ _ => True) eq
      exact (show True = False from b).mp trivial
    obtain ⟨he,hu⟩ := aff z nzs
    have eq := hz.symm.trans hu
    have ex := congrArg (fun P : Point ((W.baseChange L).baseChange ℂ) =>
      match P with | .zero => (0:ℂ) | .some x _ _ => x) eq
    have ey := congrArg (fun P : Point ((W.baseChange L).baseChange ℂ) =>
      match P with | .zero => (0:ℂ) | .some _ y _ => y) eq
    change algebraMap L ℂ (algebraMap K L (xK i)) = Xcoord z at ex
    change algebraMap L ℂ (algebraMap K L (yK i)) = Ycoord z / 2 at ey
    change _ = -2 * Xcoord z / Ycoord z
    rw [map_div₀,map_neg,map_div₀,map_neg,ex,ey,div_div_eq_mul_div]
    ring
  refine ⟨complexParam,?_⟩
  obtain ⟨_,_,kummer⟩ := finiteKummerBound_of_markedEnd prodVar curve prodMark prodCoord
    factors singles factorEq singleEq W P (torsionCountOfPeriods W exp Λ hexp hinj exactness)
    curvePoint galois prodBase ind cd
  obtain ⟨logp,hp,hadd,hinv,F,_,_,_,_,a,rad,ha,hsmall,hrad,hid⟩ :=
    twist_rational_data ground embL localMap (fun j => dRatio j / Θ j) tq normUnit small W P kummer
  have hroot (j : PairIndex I) : ∃ y : Kˣ, algebraMap K L (y : K) = algebraMap F L (a j : F) := by
    obtain ⟨y,hy⟩ := roots (algebraMap F L (a j : F)) (by
      rw [← map_pow,← Units.val_pow_eq_pow_val,ha,Units.val_one,map_one])
    have yn : y ≠ 0 := by
      intro h
      rw [h,map_zero] at hy
      exact ((map_ne_zero (algebraMap F L)).mpr (a j).ne_zero) hy.symm
    exact ⟨Units.mk0 y yn,hy⟩
  choose ω hω using hroot
  have untwist : ∀ σ : L →+* Cp, (∀ x : K, σ (algebraMap K L x) = embL (algebraMap K L x)) →
          ∀ i, localMap (dRatio i / Θ i) / σ (algebraMap K L (ω i : K)) * localMap (NormedSpace.exp (tq i)) =
            localMap (NormedSpace.exp (logp (dRatio i / Θ i) + tq i)) := by
    intro σ hσ i
    rw [hσ,hω]
    exact hid embL (fun _ => rfl) i
  obtain ⟨sections,kernel₁,hpp,c,kernel,hc,axisCompare⟩ := goodLineMarked
    f arrow v sq incl π pr fan EModel zero fullcharts split rigid e₀.hom d₀ lineMap lineSquare lineProj lineAxis
  let baseArrow := Pi.lift pk
  let sectionArrow := Pi.lift (fun j => sectionPoint j ≫ localSection j)
  have hw : baseArrow ≫ fibreBaseArrow I B = sectionArrow ≫ fibreTupleArrow f := by
    apply Pi.hom_ext
    intro j
    simp only [baseArrow,sectionArrow,fibreBaseArrow,fibreTupleArrow,Category.assoc,Pi.lift_comp_π,
      Pi.lift_comp_π_assoc,section_eq,openPoint]
  let R₀ : schemePoints G (Over.mk (𝟙 (Spec (.of K)))) := Additive.ofMul (sq.lift baseArrow sectionArrow hw)
  obtain ⟨R,baseEq,rows⟩ := twist_scheme_rows (L := L)
    (fun i => arrow ≫ Pi.π (fun _ : I => B) i) (fun j => v ≫ Pi.π S j) c incl
    (by intro i; rw [← Category.assoc, kernel, Category.assoc, MonObj.one_comp, MonObj.comp_one])
    hc R₀ (fun j => (dK j)⁻¹)
  have proj : (fun k => identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) k)
      (restrictPoints G (fieldPointArrow K L) R))) = fun j => weierstrassBasePoint W L (P j) := by
    funext k
    rw [baseEq,← basePoint]
    apply congrArg identify
    apply Additive.toMul.injective
    change (fieldPointArrow K L ≫ sq.lift baseArrow sectionArrow hw) ≫ arrow ≫ Pi.π _ k = _
    rw [Category.assoc,← Category.assoc (sq.lift _ _ _),sq.lift_fst]
    simp only [baseArrow,Pi.lift_comp_π] <;> rfl
  let markOpen := fun j => fieldPointArrow K L ≫ sectionPoint j
  have markEq (j : PairIndex I) : mapFieldPoints (v ≫ Pi.π S j) (restrictPoints G (fieldPointArrow K L) R) =
      Additive.ofMul (markOpen j ≫ localSection j) + Additive.ofMul
        (unitPoint K L Unit (fun _ => Additive.ofMul (Units.map (algebraMap K L).toMonoidHom (dK j))) ≫ incl j) := by
    rw [rows,inv_inv]
    apply congrArg (fun y => y + _)
    apply Additive.toMul.injective
    change (fieldPointArrow K L ≫ sq.lift baseArrow sectionArrow hw) ≫ v ≫ Pi.π S j = _
    rw [Category.assoc,← Category.assoc (sq.lift _ _ _),sq.lift_snd]
    simp only [sectionArrow,Pi.lift_comp_π,markOpen,Category.assoc] <;> rfl
  have frame := fun j => goodLineFrame W identify (f j) (sections j) (incl j) (kernel₁ j)
    (openIncl j) (localSection j) (section_eq j) (embed j) (baseC j) exp (complexPointEmbedding W L)
    (compat j) (value j) (unit j) (axis₀ j) (D j) (mulValue j)
    (fun z => sigmaInverse sigma z (log (weierstrassBasePoint W L (P j.val.2)))) (formulaAt j) (algebraMap K L (-xK j.val.2 / yK j.val.2))
  choose coord axisLaw outside onSection comparison using frame
  refine ⟨coord,axisLaw,outside,onSection,comparison,?_⟩
  have raw : ∀ σ : L →+* Cp, (∀ a : K, σ (algebraMap K L a) = embL (algebraMap K L a)) →
      ∀ j, σ (coord j (mapFieldPoints (v ≫ Pi.π S j) (restrictPoints G (fieldPointArrow K L) R))) =
        localMap (smallS j * dRatio j) := by
    intro σ hσ j
    rw [markEq,axisLaw,onSection,map_mul,map_mul]
    exact congrArg₂ (· * ·) ((hσ _).trans (sval j)) ((hσ (dK j : K)).trans (dval j))
  have mul := fun j => goodLineMul (f j) (incl j) (kernel₁ j) (embed j) (baseC j) exp
    (fun y hy => by rw [compat j y, hy, map_zero, map_zero]) (value j) (unit j) (axis₀ j) (D j) (mulValue j)
  obtain ⟨Rstar,projStar,places,run⟩ := untwisted_line_model W exp Λ hexp hinj exactness G B f arrow v sq identify hb₀ R P
    incl sections kernel₁ mul proj kummer quasi sigma periods h₁ h₂ h₃ A Xcoord Ycoord ζ d
    aff zeroes log law span embed baseC ontoC compat value unit nz shift axis₀ D smooth mulValue
    bad fin U openIncl localSection section_eq cover formulaAt oriented r₀ hb ground c kernel hc
    s hs π pr fan EModel zero fullcharts split rigid hu e₀ d₀ hpp axisCompare finite etale hr e hdim ha₀ ht ht1 hc₀ z
    targets data ext flux seed power E c₁ K₀ C₀ epsCount hepsCount hz₁ hE hconst hzc hC₀
    u T A₁ C hT hu₁ huz ω embL localMap logp smallS dRatio Θ tq hsq hΘ small untwist coord axisLaw raw hv hepsCount₁

  refine ⟨logp,hp,hadd,hinv,rad,hsmall,hrad,Rstar,projStar,places,?_⟩
  intro a
  let zC := fun i => log (weierstrassBasePoint W L (P i))
  let sC := fun i => -2 * Xcoord (zC i) / Ycoord (zC i)
  let row := fun j : PairIndex I => j.val.1
  let col := fun j : PairIndex I => j.val.2
  let V := fun j : PairIndex I => value j (embed j (mapFieldPoints (v ≫ Pi.π S j)
    (restrictPoints G (fieldPointArrow K L) Rstar))) (zC (row j))
  have hV : ∀ j, V j ≠ 0 := twist_value_mark f arrow v sq identify (complexPointEmbedding W L)
    exp (restrictPoints G (fieldPointArrow K L) Rstar) _ projStar embed baseC compat value nz zC (fun i => law _)
  obtain ⟨htC,hγ,hΩ,hw,hwc⟩ := twist_marked_input Λ quasi oriented row col zC sC ζ (zC ∘ col) V hV a
  exact ⟨htC,hγ,hΩ,hw,hwc,run _ hw⟩

#print axioms affine_end_stopping
end Q484.Height
