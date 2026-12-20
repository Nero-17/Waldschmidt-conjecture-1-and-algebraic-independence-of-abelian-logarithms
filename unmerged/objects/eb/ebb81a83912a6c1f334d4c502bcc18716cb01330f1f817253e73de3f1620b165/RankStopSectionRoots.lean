import Q484.HeightFull.RankStopMassRootActual
import Q484.HeightFull.RankStopActualSection
import Q484.HeightFull.RankStopCoprime
import Q484.HeightFull.MarkedOrbitSectionPoint
import Q484.HeightFull.RankStopOutcomePicked
import Q484.HeightFull.RankStopWaveField
import Q484.HeightFull.RankStopPickedReadAt
import Q484.HeightFull.RankStopTwistZero
import Q484.HeightFull.RankStopReadyInput
import Q484.HeightFull.RankStopChosenValueLate
open IsDedekindDomain
open Q484.HeightGrid.Direct Q484.Signed Q484.Main Q484.Readout Q484.Crystal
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

set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
def rankStopSectionRoots {p : ℕ} [Fact p.Prime] {Cp : Type} [NormedField Cp] [IsUltrametricDist Cp]
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ (Point (W.baseChange L)))
    (P : I → W.Point)
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (quasi : ℤ × ℤ →+ ℂ) (Xcoord Ycoord ζ : ℂ → ℂ)
    (log : Point (W.baseChange L) → ℂ)
    {Cplx : PairIndex I → Type} [∀ j, AddCommGroup (Cplx j)]
    (embed : ∀ j, fieldRows (S j) L →+ Cplx j)
    (value : ∀ j, Cplx j → ℂ → ℂ)
    (r₀ b : ℕ)
    [Algebra.IsAlgebraic K L] [IsGalois K L]
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]
    (ground : IntermediateField K L) [FiniteDimensional K ground]
    (embL : L →+* Cp) (localMap : ℚ_[p] →+* Cp)
    (smallS dRatio Θ tq : PairIndex I → ℚ_[p])
    (coord : ∀ j, fieldRows (S j) L → L)
    (hb : 0 < b) (mult : ℕ) (hm : 2 ≤ mult) (a : PairIndex I → ℤ)
    (poly : MvPolynomial (MarkIndex I (PairIndex I)) ℚ) (choice : MarkIndex I (PairIndex I) → ℤ)
    (x : MarkParam I (PairIndex I) → ℚ_[p])

    [Nonempty I] [Algebra K ℂ] (τ : L →ₐ[K] ℂ) : Prop :=
    ∀ logp : ℚ_[p] → ℚ_[p], logp p = 0 →
      (∀ x y : ℚ_[p], x ≠ 0 → y ≠ 0 → logp (x*y) = logp x + logp y) →
      (∀ y : ℚ_[p], ‖y‖ ≤ twistRadius p → logp (NormedSpace.exp y) = y) →
    ∀ rad : ℝ, (∀ j, ‖logp (dRatio j / Θ j) + tq j‖ < rad) →
      rad < (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) →
    ∀ Rstar : schemePoints G (Over.mk (𝟙 (Spec (.of K)))),
    ((fun k => identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) k)
      (restrictPoints G (fieldPointArrow K L) Rstar))) =
      fun j => weierstrassBasePoint W L (P j)) →
    (∀ (M : Type) [Field M] [NumberField M] [Algebra K M] [FiniteDimensional K M]
        [Algebra M L] [IsScalarTower K M L],
      ∃ σ : ↥(primesOverFinset (markedPlace (embL.comp (algebraMap K L))) (𝓞 M)) → L →+* Cp,
      (∀ place (a : K), σ place (algebraMap K L a) = embL (algebraMap K L a)) ∧
      (∀ place, markedPlace ((σ place).comp (algebraMap M L)) = place.val) ∧
      ∀ place j, σ place (coord j (mapFieldPoints (v ≫ Pi.π S j) (restrictPoints G (fieldPointArrow K L) Rstar))) /
          localMap (smallS j * Θ j * NormedSpace.exp (-tq j)) =
          localMap (NormedSpace.exp (logp (dRatio j / Θ j) + tq j))) →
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
    let w := twistStoppedVector row col 1 Ω (twistLiftColumns (fun i => mult • zC i) (fun i => mult • tC i)) (mult • gamma) 0
    (∀ i, tC i - ζ (zC i) = -(1 / sC i)) →
    (∀ j, Complex.exp (gamma j - tC (row j) * zC (col j)) = V j) →
    twistComparison Ω row bC (ζ ∘ (zC ∘ col)) (zC ∘ col) gamma twistTau (twistV Ω bC) (-gamma) Ω.adjugate Ω.adjugate →
    w .scalar ≠ 0 → (∀ j, w (.center j) = mult • gamma j) →
    let dcol := Fintype.card (MarkWord I (PairIndex I) (2*r₀))
    ∀ j : ℕ → ℕ, Tendsto (fun t => stageSize dcol (level b dcol t) (j t)) atTop atTop →
      (∀ᶠ t in atTop, markStopped r₀ dcol w (cutoff b t) (level b dcol t) (j t)) →
      (∀ᶠ t : ℕ in atTop, ∀ i < j t,
        cutoff b t i ≤ ((2^((stageSize dcol (level b dcol t) (j t))^4) : ℕ) : ℤ) ∧
        stageError dcol (level b dcol t) i ≤ ((2:ℝ)^(2*(stageSize dcol (level b dcol t) (j t))^5))⁻¹) →
    let k₁ := 2*r₀
    ∀ (incMap : ∀ j, Additive Lˣ →+ fieldRows (S j) L)
      (hex : ∀ j y, identify (mapFieldPoints (L := L) (f j) y) = 0 ↔ ∃ z, incMap j z = y),
    (∀ j z, (incMap j z).toMul = unitPoint K L Unit (fun _ => z) ≫ incl j) →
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
    ∀ (seq q : ℕ → ℕ) (_ : PaperScale seq deg) (nz : ∀ t, NeZero (seq t ^ k₁))
      (hq : ∀ t, q t ∣ (seq t ^ k₁)) (hd : ∀ t, ∀ l : ↥(pool t), l.val ∣ (seq t ^ k₁)),
    letI := nz
    (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
      ConditionedAt base (pureCoordinates (2*r₀) w) (forms t) (pool t) p k₁
        (stageSize d (levels t) (j t)) (q t)) →
    ∀ (fields : ℕ → IntermediateField K L)
      (fin : ∀ t, FiniteDimensional K (fields t))
      (normal : ∀ t, Normal K (fields t)),
    (∀ t, ground ≤ fields t ∧ IsColumnComposite G B (seq t ^ k₁) Rstar ground (fields t)) →
    let M := fun t => ↥(fields t)
    letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
    letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
    letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
    (∀ᶠ t in atTop, (Module.finrank ℚ (M t) : ℝ) + Q484.Division.rootDiscr (M t) ≤
      (seq t : ℝ) ^ (k₁ * (labelExponent I + 2) + 1)) →
    (∀ t, Function.Surjective (torsionProjection (seq t ^ k₁) (towerPoints K (M t) L G))) →
    (∀ t, Function.Surjective (torsionProjection (seq t ^ k₁) (towerPoints K (M t) L B))) →
    let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
      (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
    let i := realizedInjection π incMap hex φ
    let projected := realizedProjection π φ
    ∀ (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
      (hQ : ∀ t, (seq t ^ k₁) • Q t = restrictPoints G (fieldPointArrow K (M t)) Rstar)
      (β : ∀ t, killedBy ((seq t ^ k₁)) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod ((seq t ^ k₁)) × ZMod ((seq t ^ k₁)))
      (basis : ∀ t, killedBy ((seq t ^ k₁)) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I ((seq t ^ k₁)))
    ,
      (∀ t z, β t z = algebraicBettiBasis W L exp Λ hexp hinj exactness (seq t ^ k₁) (NeZero.ne _) (ha _ (NeZero.ne _))
        (centerRestrict (seq t ^ k₁) identify (torsionProjection (seq t ^ k₁) (towerPoints K (M t) L B) z))) →
      (∀ t z, (basis t z).1 = coordinateKilledBy (seq t ^ k₁) I
        (algebraicBettiBasis W L exp Λ hexp hinj exactness (seq t ^ k₁) (NeZero.ne _) (ha _ (NeZero.ne _)))
        (torsionProjection (seq t ^ k₁) projected (torsionProjection (seq t ^ k₁) (towerPoints K (M t) L G) z)))
      → (∀ t z w, torsionProjection (seq t ^ k₁) (towerPoints K (M t) L G) z =
          torsionProjection (seq t ^ k₁) i w →
        (basis t z).2 = coordinateKilledBy (seq t ^ k₁) (PairIndex I)
          (canonicalBettiRoot L (seq t ^ k₁) (NeZero.ne _)) w) →
    RankStopStable (fun j : PairIndex I => j.val.1) (fun j => j.val.2) (1/((mult:ℤ):ℂ)) r₀ w H j levels →
    ∀ root : ∀ t, ZMod (seq t ^ k₁) ≃+ killedBy (seq t ^ k₁) (Additive (fields t)ˣ),
    (∀ t, ((τ.comp (fields t).val).restrictScalars ℚ) ((root t 1).val.toMul : fields t) =
        Complex.exp (2 * Real.pi * Complex.I / ((seq t ^ k₁ : ℕ):ℂ))) →
    (∀ᶠ t in atTop, mult.Coprime (seq t ^ k₁)) →
    ChosenOrbitSequenceAt row col r₀ poly choice p x seq

theorem rankStopSectionRootsActual  {p : ℕ} [Fact p.Prime] {Cp : Type} [NormedField Cp] [IsUltrametricDist Cp]
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ (Point (W.baseChange L)))
    (P : I → W.Point)
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (quasi : ℤ × ℤ →+ ℂ) (Xcoord Ycoord ζ : ℂ → ℂ)
    (log : Point (W.baseChange L) → ℂ)
    {Cplx : PairIndex I → Type} [∀ j, AddCommGroup (Cplx j)]
    (embed : ∀ j, fieldRows (S j) L →+ Cplx j)
    (value : ∀ j, Cplx j → ℂ → ℂ)
    (r₀ b : ℕ)
    [Algebra.IsAlgebraic K L] [IsGalois K L]
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]
    (ground : IntermediateField K L) [FiniteDimensional K ground]
    (embL : L →+* Cp) (localMap : ℚ_[p] →+* Cp)
    (smallS dRatio Θ tq : PairIndex I → ℚ_[p])
    (coord : ∀ j, fieldRows (S j) L → L)
    (hb : 0 < b) (mult : ℕ) (hm : 2 ≤ mult) (a : PairIndex I → ℤ)
    (poly : MvPolynomial (MarkIndex I (PairIndex I)) ℚ) (choice : MarkIndex I (PairIndex I) → ℤ)
    (x : MarkParam I (PairIndex I) → ℚ_[p])

    [Nonempty I] [Algebra K ℂ] (τ : L →ₐ[K] ℂ)
    (axis : ∀ j (a : Additive Lˣ), value j (embed j (Additive.ofMul (unitPoint K L Unit (fun _ => a) ≫ incl j))) 0 =
      algebraMap L ℂ (a.toMul : L))
    (run : rankStopSectionRoots W exp Λ hexp hinj exactness G B f arrow v sq identify P incl quasi Xcoord Ycoord ζ log embed value r₀ b ground embL localMap smallS dRatio Θ tq coord hb mult hm a poly choice x τ) :
    rankStopActualSectionSupply W exp Λ hexp hinj exactness G B f arrow v sq identify P incl quasi Xcoord Ycoord ζ log embed value r₀ b ground embL localMap smallS dRatio Θ tq coord hb mult hm a poly choice x := by
  unfold rankStopSectionRoots at run
  unfold rankStopActualSectionSupply
  intro logp hlog hmul he rad hr hu Rstar proj ext zC sC row col V tC gamma Ω bC w
    ht hg hcomp hsc hcent dcol j growth stop prev k₁ incMap hex hinc ha d H levels base pool primes deg forms
    seq q scale nz hq hdpool nz' sample fields fin normal composite M nf gal ft size surG surB
    π φ i projected Q hQ β basis hβ hproj htor stable
  letI := nz
  obtain ⟨root,hr₀⟩ := rankStopMassRootActual f arrow v sq identify incl (fun j y => value j (embed j y) 0)
    axis incMap hex hinc τ fields (fun t => seq t ^ k₁) surG
  exact run logp hlog hmul he rad hr hu Rstar proj ext ht hg hcomp hsc hcent j growth stop prev
    incMap hex hinc seq q scale nz hq hdpool sample fields fin normal composite size surG surB
    Q hQ β basis hβ hproj htor stable root hr₀ (rankStopCoprime hb (show 0 < mult by omega) growth sample)
#print axioms rankStopSectionRootsActual
end Q484.Height
