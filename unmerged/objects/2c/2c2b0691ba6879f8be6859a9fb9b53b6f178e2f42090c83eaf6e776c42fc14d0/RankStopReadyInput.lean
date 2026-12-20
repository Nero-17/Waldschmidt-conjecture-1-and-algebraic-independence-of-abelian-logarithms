import Q484.HeightFull.RankStopMarkedValueStopping
import Q484.HeightFull.ChosenValueLate
import Q484.HeightFull.MarkedValueStopping
import Q484.HeightFull.ChosenStage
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
def rankStopReadyInput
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
    (quasi : ℤ × ℤ →+ ℂ)
    (Xcoord Ycoord ζ : ℂ → ℂ)
    (log : Point (W.baseChange L) → ℂ)
    {Cplx : PairIndex I → Type} [∀ j, AddCommGroup (Cplx j)]
    (embed : ∀ j, fieldRows (S j) L →+ Cplx j)
    (value : ∀ j, Cplx j → ℂ → ℂ)
    (r₀ b p : ℕ)
    [Algebra.IsAlgebraic K L] [IsGalois K L]
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]
    (ground : IntermediateField K L)
    {dimC : ℕ} (e : Fin dimC ≃ Col I (PairIndex I)) (θ E C₀ u T C : ℝ) : Prop :=
    ∀ (Rstar : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (projStar : (fun k => identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) k)
      (restrictPoints G (fieldPointArrow K L) Rstar))) =
      fun j => weierstrassBasePoint W L (P j))
    (mult : ℕ) (hmult : 2 ≤ mult) (gamma : PairIndex I → ℂ),
    let zC := fun i => log (weierstrassBasePoint W L (P i))
    let sC := fun i => -2 * Xcoord (zC i) / Ycoord (zC i)
    let row := fun j : PairIndex I => j.val.1
    let col := fun j : PairIndex I => j.val.2
    let V := fun j : PairIndex I => value j (embed j (mapFieldPoints (v ≫ Pi.π S j)
      (restrictPoints G (fieldPointArrow K L) Rstar))) (zC (row j))
    let tC := fun i => ζ (zC i) - 1 / sC i
    let Ω := twistPeriods Λ quasi
    let bC := twistLiftColumns zC tC
    let w := twistStoppedVector row col 1 Ω (twistLiftColumns (fun i => mult • zC i) (fun i => mult • tC i)) (mult • gamma) 0
    ∀ (hγ : ∀ j, Complex.exp (gamma j - tC (row j) * zC (col j)) = V j)
    (incMap : ∀ j, Additive Lˣ →+ fieldRows (S j) L)
    (hex : ∀ j y, identify (mapFieldPoints (L := L) (f j) y) = 0 ↔ ∃ z, incMap j z = y)
    (hinc : ∀ j z, (incMap j z).toMul = unitPoint K L Unit (fun _ => z) ≫ incl j)
    (seq q j : ℕ → ℕ),
    let k₁ := 2*r₀
    let ha := torsionCountOfPeriods W exp Λ hexp hinj exactness
    let d := Fintype.card (MarkWord I (PairIndex I) (2*r₀))
    let H := cutoff b
    let levels := level b d
    let base := fun _ : Fin (2*r₀) => (Col.scalar : Col I (PairIndex I))
    let pool := scaledPool b j
    let deg := fun t => degree b t (j t)
    let forms := fun t => stageForms (symmetryForms (Col I (PairIndex I)) (2*r₀))
      (pureCoordinates (2*r₀) w) (H t) (stageError d (levels t)) (j t)
    ∀ (growth : Tendsto (fun t => stageSize d (levels t) (j t)) atTop atTop)
      (scale : PaperScale seq deg) (nz : ∀ t, NeZero (seq t ^ k₁))
      (sample : ∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
        ConditionedAt base (pureCoordinates (2*r₀) w) (forms t) (pool t) p k₁
          (stageSize d (levels t) (j t)) (q t))
      (fields : ℕ → IntermediateField K L)
      (fin : ∀ t, FiniteDimensional K (fields t))
      (normal : ∀ t, Normal K (fields t))
      (ground' : ∀ t, ground ≤ fields t ∧ IsColumnComposite G B (seq t ^ k₁) Rstar ground (fields t)),
    letI := nz
    let M := fun t => ↥(fields t)
    letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
    let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
      (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
    let i := realizedInjection π incMap hex φ
    let p := realizedProjection π φ
    ∃ K₀ : ℝ, ∀ᶠ t in atTop, ∃ (Q : schemePoints G (Over.mk (fieldSpecMap K (M t))))
      (hQ : (seq t ^ k₁) • Q = restrictPoints G (fieldPointArrow K (M t)) Rstar)
      (β : killedBy ((seq t ^ k₁)) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod ((seq t ^ k₁)) × ZMod ((seq t ^ k₁)))
      (basis : killedBy ((seq t ^ k₁)) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I ((seq t ^ k₁)))
    ,
      (∀ z, (basis z).1 = coordinateKilledBy (seq t ^ k₁) I
        (algebraicBettiBasis W L exp Λ hexp hinj exactness (seq t ^ k₁) (NeZero.ne _) (ha _ (NeZero.ne _)))
        (torsionProjection (seq t ^ k₁) p (torsionProjection (seq t ^ k₁) (towerPoints K (M t) L G) z)))
      ∧ (∀ z w, torsionProjection (seq t ^ k₁) (towerPoints K (M t) L G) z =
          torsionProjection (seq t ^ k₁) i w →
        (basis z).2 = coordinateKilledBy (seq t ^ k₁) (PairIndex I)
          (canonicalBettiRoot L (seq t ^ k₁) (NeZero.ne _)) w) ∧
    let σ :=  
      (columnProduct (scaledColumnLinear ((seq t ^ k₁)) (restrictPoints G (fieldPointArrow K (M t)) Rstar)
        Q hQ (fun g : M t ≃ₐ[K] M t => smul_extendPoints g Rstar) basis (mult : ℤ))
        (pureRepresentation ((seq t ^ k₁)) β))
    ModelAt K (M t) k₁ dimC (seq t) ((deg t:ℝ)^((1+θ)/2))
      (k₁ * (labelExponent I + 2) + 1) 1 1 E K₀ C₀ u T 1 C ⊥ (fun g => orbitGridUnit e (σ g)) (w ∘ e)

#print axioms rankStopReadyInput
end Q484.Height
