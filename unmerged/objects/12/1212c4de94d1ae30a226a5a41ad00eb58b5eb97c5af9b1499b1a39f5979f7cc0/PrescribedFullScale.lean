import Q484.HeightFull.PrescribedBounded
import Q484.SignedFull.TotalSampling
import Q484.SignedFull.PoincareBounded
import Q484.SignedFull.ScaledFullBudget
import Q484.HeightFull.UniformCost
import Q484.SignedFull.MarkedFamilyFieldCharts
import Q484.SignedFull.MarkedFamilyGalois
import Q484.Height.GeometricPoincare
import Q484.HeightGrid.UpperGalois
open CategoryTheory.Limits
open Filter Q484.Criterion
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Main Q484.Signed Q484.Scales Q484.Division IntermediateField
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits cartierFact
variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K] [NumberField K] [DecidableEq K] [Field L] [CharZero L] [Algebra K L] 
   [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic]
  (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
  (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
  (ha : ∀ m : ℕ, m ≠ 0 → Nat.card (killedBy m (Point (W.baseChange L))) = m ^ 2)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

local notation "El" => Point (W.baseChange L)
local notation "BaseCoord" => algebraicBettiBasis W L exp Λ hexp hinj exactness
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem prescribed_poincare_full_scale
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
    (P : I → W.Point) (tower : Nat.Primes → ℕ → I → El)
    (start : ∀ l j, l.val • tower l 0 j = weierstrassBasePoint W L (P j))
    (step : ∀ l k j, l.val • tower l (k+1) j = tower l k j)
    (incMap : ∀ j, Additive Lˣ →+ schemePoints (S j) (Over.mk (fieldSpecMap K L)))
    (surj :  ∀ j, Function.Surjective (identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))))
    (inj : ∀ j, Function.Injective (incMap j))
    (hex : ∀ j y, identify (mapFieldPoints (L := L) (f j) y) = 0 ↔ ∃ z, incMap j z = y)
    (inc : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) j z, incMap j (g • z) = g • incMap j z)
    (proj : ((fun k => identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) k)
      (restrictPoints G (fieldPointArrow K L) R)))) =
      fun j => weierstrassBasePoint W L (P j))
    (ho : letI : TopologicalSpace El := ⊥
          IsOpen ((adelicKummerMap W L P tower start step).range : Set (adelicTate I El)))
    (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : El => m • a))
    (frames : ∀ᶠ l : Nat.Primes in Filter.cofinite,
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
    Nonempty (∀ j : PairIndex I, RigidFrame l.val (weierstrassBasePoint W L (P j.val.2))
      ⟨tower l 0 j.val.2, start l j.val.2⟩
      (weierstrassKernel_base W L l.val (P j.val.2)) (incMap j) (π j) e))
    (r₀ : ℕ) (w : Col I (PairIndex I) → ℂ)
    (hw₀ : w .scalar ≠ 0) {b : ℕ} (hb : 0 < b) {j : ℕ → ℕ}
    (stop : ∀ᶠ t in atTop, let d := Fintype.card (MarkWord I (PairIndex I) (2*r₀))
      markStopped r₀ d w (cutoff b t) (level b d t) (j t))
    [Algebra.IsAlgebraic K L] [IsGalois K L]
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]
    (ground : IntermediateField K L) [FiniteDimensional K ground]
    (T : Finset ℕ)
    (models : let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
              let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
                (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
              let i := realizedInjection π incMap hex φ
              let p := realizedProjection π φ
              ∀ p' : fieldRows G L →+ (I → fieldRows B L),
                (∀ y j, identify (p' y j) = p y j) →
                ∀ᶠ N in atTop, HasModelsOutside G B N R i p' T)
    {k₁ width : ℕ} (hk : 2 ≤ k₁) (hw : 0 < width)
    {C₀ E₀ T₀ E₁ : ℝ} (hC₀ : 1 ≤ C₀)
    (hT₀ : C₀+1 < T₀) (hE₀ : C₀ ≤ E₀) (hE₁ : 2 ≤ E₁)
    (size : ℕ) (p : ℕ) (hp : p.Prime) (a : ℝ) (haPos : 0 < a)
    (ha₀ : 1 / (b : ℝ) ≤ a) :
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
    (∀ᶠ t in atTop, (Module.finrank ℚ (M t) : ℝ) + rootDiscr (M t) ≤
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
  intro d H levels base pool
  letI : ∀ t, ∀ l : ↥(pool t), Fact l.val.Prime :=
    fun t l => ⟨(Finset.mem_filter.mp l.property).2⟩
  intro deg y r forms
  have hj : ∀ᶠ t in atTop, j t < d := stop.mono fun _ h => h.1
  obtain ⟨bit,hsmall,many,nonempty,sampling⟩ :=
    scaled_marked_sampling r₀ d rfl w hw₀ hb stop p k₁ hp (by omega)
  obtain ⟨q,sel⟩ := choose_nat_eventually (P := fun t q =>
    ConditionedAt base (pureCoordinates (2*r₀) w) (forms t) (pool t) p k₁
      (stageSize d (levels t) (j t)) q) sampling
  obtain ⟨seq,aux,scale,nz,hq,hd,selected⟩ := total_sampling hb hj (by omega : 0 < k₁)
    (fun _ _ h => (Finset.mem_filter.mp h).2) sel
  refine ⟨seq,aux,scale,nz,hq,hd,selected,?_⟩
  obtain ⟨u,hy,hD,bounds,budget⟩ := scaled_full_budget hb hj ha₀
  exact prescribed_poincare_bounded W exp Λ hexp hinj exactness ha G B
    f arrow v sq identify hb₀ R n nonzero E skew unit P tower start step incMap surj inj hex inc proj ho
    div frames r₀ w H j levels bit hsmall pool nonempty many ground T models scale hk hw hC₀ hT₀ hE₀ hE₁
    size hq hd base y hy r u (scaledX b j) (scaledFullX b j) 1 a one_pos haPos hD bounds budget

#print axioms prescribed_poincare_full_scale
end Q484.Height
