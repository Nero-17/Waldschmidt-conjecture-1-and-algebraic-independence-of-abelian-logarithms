import Q484.HeightFull.RankStopFrequencyGalois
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
open Q484.Main Q484.Division IntermediateField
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
theorem rankStopFrequencyBounded
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ El)
    (hb : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) y, identify (g • y) = g • identify y)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (n : ℤ) (nonzero : n ≠ 0) (m : ℤ) (hm : m ≠ 0)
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
    (r₀ : ℕ) (w : Col I (PairIndex I) → ℂ) (H : ℕ → ℕ → ℤ)
    (j levels bit : ℕ → ℕ)
    (hsmall : ∀ᶠ t in atTop, ∀ i < j t, H t i ≤ (2:ℤ)^(bit t)) (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (hp : ∀ᶠ t in atTop, (pool t).Nonempty)
    (many : ∀ q : ℕ, ∀ᶠ t in atTop,
      2*(q + bit t * (Fintype.card (MarkWord I (PairIndex I) (2*r₀))+1)) ≤ (pool t).card)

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
    {seq deg q : ℕ → ℕ} (scale : Q484.Scales.PaperScale seq deg)
    {k₁ : ℕ} (hk : 2 ≤ k₁) [∀ t, NeZero ((seq t ^ k₁))]
    (hq : ∀ t, q t ∣ (seq t ^ k₁)) (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ (seq t ^ k₁))
    (base : MarkWord I (PairIndex I) (2*r₀))

    (y : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (r u : ℕ → ℕ) (b x : ℕ → ℝ) (c a : ℝ)
    (hc : 0 < c) (haPos : 0 < a) (hD : Tendsto (fun t => (deg t : ℝ)) atTop atTop)
    (bounds : ∀ᶠ t in atTop, 0 < r t ∧ 0 < y t ∧ ∀ p ∈ pool t, y t ≤ p)
    (budget : ∀ᶠ t in atTop, 8 * (r t * u t) ≤ (pool t).card ∧
      (∀ p ∈ pool t, b t ≤ 1 / (p:ℝ)) ∧ 0 ≤ x t ∧ x t ≤ 1 ∧
      x t ≤ u t * b t ∧ c * (deg t : ℝ) ^ (-a / 2) ≤ (x t / 2) ^ (r t)) :

    (-E 0 1 = 1 ∨ -E 0 1 = -1) ∧
    ∃ (fieldC : ℝ) (fields : ℕ → IntermediateField K L)
      (fin : ∀ t, FiniteDimensional K (fields t))
      (normal : ∀ t, Normal K (fields t)),
    (∀ t, ground ≤ fields t ∧ IsColumnComposite G B (seq t ^ k₁) R ground (fields t)) ∧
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
      (columnProduct (scaledColumnLinear ((seq t ^ k₁)) (restrictPoints G (fieldPointArrow K (M t)) R)
        (Q t) (hQ t) (fun g : M t ≃ₐ[K] M t => smul_extendPoints g R) (basis t) m)
        (pureRepresentation ((seq t ^ k₁)) (β t)))
    let F := fun t => stageForms (symmetryForms (Col I (PairIndex I)) (2*r₀)) (pureCoordinates (2*r₀) w)
      (H t) (stageError (Fintype.card (MarkWord I (PairIndex I) (2*r₀))) (levels t)) (j t)
    let W := fun t (p : ↥(pool t)) => reducedEquationLattice p.val (F t)
    ∀ (B : ∀ t, ∀ p : ↥(pool t), Submodule (ZMod p.val) (MarkWord I (PairIndex I) (2*r₀) → ZMod p.val))
      [∀ t, ∀ p : ↥(pool t), Fintype (B t p →ₗ[ZMod p.val] W t p)]
      (h : ∀ t, ∀ p : ↥(pool t), IsCompl (W t p) (B t p)),
      (∀ᶠ t in atTop, ∀ z : ∀ p : ↥(pool t), B t p →ₗ[ZMod p.val] W t p,
        FrequencyCount base (pool t) (hq t) (hd t) (F t) (B t) (h t)
          (σ t) (r t) (y t) z ((deg t : ℝ) ^ (-a))) →
      RankStopStable (fun j : PairIndex I => j.val.1) (fun j => j.val.2) (((-E 0 1 : ℤ) : ℂ)/m) r₀ w H j levels := by
  obtain ⟨sign, image⟩ := geometric_poincare_image W G exp Λ hexp hinj exactness ha
    f arrow v sq identify hb R n nonzero E skew unit P tower start step incMap surj inj hex inc proj ho
  let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
  let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
      (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
  let i := realizedInjection π incMap hex φ
  let p := realizedProjection π φ
  have hi : Function.Injective i := φ.symm.injective.comp (fibreInjection_injective π incMap hex inj)
  have hp' : Function.Surjective p := (fibreProjection_surjective π surj).comp φ.surjective
  have he : ∀ y, p y = 0 ↔ ∃ z, i z = y := by
    intro t
    change fibreProjection π (φ t) = 0 ↔ ∃ z, φ.symm (fibreInjection π incMap hex z) = t
    rw [fibre_exact π incMap hex]
    apply exists_congr
    intro z
    constructor
    · intro h
      rw [h, φ.symm_apply_apply]
    · intro h
      exact (φ.apply_symm_apply _).symm.trans (congrArg φ h)
  let p' : fieldRows G L →+ (I → fieldRows B L) :=
    { toFun := fun y j => identify.symm (p y j)
      map_zero' := by ext j; simp
      map_add' := by intro y z; funext j; simp }
  have commute (y) (j) : identify (p' y j) = p y j := identify.apply_symm_apply _
  have he' : ∀ y, p' y = 0 ↔ ∃ z, i z = y := by
    intro z
    rw [← he]
    constructor
    · intro h; funext j; rw [← commute,h]; exact identify.map_zero
    · intro h; funext j; apply identify.injective; rw [commute,h]; exact identify.map_zero.symm
  obtain ⟨fieldC,cost⟩ := uniform_composite_cost G B R i p' hi he' ground T
  let N := fun t => seq t ^ k₁
  letI : ∀ t, Finite (killedBy (N t) El) := fun t =>
    Nat.finite_of_card_ne_zero (by rw [ha _ (NeZero.ne (N t))]; exact pow_ne_zero _ (NeZero.ne _))
  choose fields hf using fun t => bounded_column_field G B (N t) R i p hi hp' he
    (div _ (NeZero.pos _)) identify (BaseCoord _ (NeZero.ne (N t)) (ha _ (NeZero.ne (N t)))) ground
  letI fin := fun t => (hf t).1
  letI normal := fun t => (hf t).2.1
  choose Q hpoint using fun t => (hf t).2.2.2.2.2
  refine ⟨sign,fieldC,fields,fin,normal,fun t => ⟨(hf t).2.2.1,(hf t).2.2.2.2.1⟩,?_⟩
  intro M
  letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
  letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
  letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
  refine ⟨?_,fun t => (hpoint t).2.1,fun t => (hpoint t).2.2,⟨Q,fun t => (hpoint t).1⟩,?_⟩
  · have grow : Tendsto N atTop atTop := (tendsto_pow_atTop (show k₁ ≠ 0 by omega)).comp scale.m_top
    filter_upwards [grow.eventually cost,grow.eventually (models p' commute)] with t ht hm
    have bound := ht hm (fields t) (hf t).2.2.2.2.1 (hf t).2.2.2.1
    simpa only [N,Nat.cast_pow,pow_mul] using bound
  intro _ _ _ _ Q₁ hQ₁ β basis hbetti ktor
  have cop : ∀ᶠ t in atTop, ∀ l : ↥(pool t), (m : ZMod l.val) ≠ 0 := by
    filter_upwards [bounds,hy.eventually (eventually_gt_atTop m.natAbs)] with t ht hlarge
    intro l hz
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd m l.val).mp hz
    have hdiv : l.val ∣ m.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdvd
    exact (hlarge.trans_le (ht.2.2 _ l.property)).not_ge
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hm) hdiv)
  have orbit := rankStopFrequencyGalois W exp Λ hexp hinj exactness ha G B
    (-E 0 1) n nonzero m hm R i p hi hp' he div identify hb r₀ w H j levels bit hsmall pool cop hp many
    (M := M) hq hd base Q₁ hQ₁ (fun t => (hpoint t).2.1) (by
      filter_upwards [image, frames] with prime hprime frame
      obtain ⟨e,alt,comparison,weil,⟨D'⟩⟩ := frame
      obtain ⟨q,d,hs,fixed,_,_,ab,tor,full⟩ :=
        hprime e alt comparison weil D' (div _ prime.property.pos)
      exact ⟨q,d,hs,fixed,ab,tor,full⟩) y hy r u b x (fun t => (deg t : ℝ)) c a hc haPos hD bounds budget
    β basis hbetti ktor
  exact orbit

#print axioms rankStopFrequencyBounded
end Q484.Height
