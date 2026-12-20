import Q484.HeightFull.UniformAction
import Q484.HeightFull.GeometricStage
open CategoryTheory.Limits
open Filter Q484.Criterion
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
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
open Q484.JointCrystal
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem uniform_frame_action
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ El)
    (hb : letI := weierstrassAction W L
          ∀ (g : L ≃ₐ[K] L) y, identify (g • y) = g • identify y)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (n : ℤ) (nonzero : n ≠ 0)
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (skew : ∀ i j, E i j = -E j i) (unit : IsUnit E.det)
    (P : I → W.Point)
    (incMap : ∀ j, Additive Lˣ →+ schemePoints (S j) (Over.mk (fieldSpecMap K L)))
    (surj :  ∀ j, Function.Surjective (identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))))
    (inj : ∀ j, Function.Injective (incMap j))
    (hex : ∀ j y, identify (mapFieldPoints (L := L) (f j) y) = 0 ↔ ∃ z, incMap j z = y)
    (inc : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) j z, incMap j (g • z) = g • incMap j z)
    (proj : ((fun k => identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) k)
      (restrictPoints G (fieldPointArrow K L) R)))) =
      fun j => weierstrassBasePoint W L (P j))
    (ho : letI : TopologicalSpace El := ⊥
          let div := divisionOfPeriods W exp Λ hexp hinj exactness
          IsOpen ((adelicKummerMap W L P (markedDivisionTower W P div)
            (markedDivisionTower_start W P div) (markedDivisionTower_step W P div)).range : Set (adelicTate I El)))
    (frames : let div := divisionOfPeriods W exp Λ hexp hinj exactness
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
    Nonempty (∀ j : PairIndex I, RigidFrame l.val (weierstrassBasePoint W L (P j.val.2))
      ⟨tower l 0 j.val.2, start l j.val.2⟩
      (weierstrassKernel_base W L l.val (P j.val.2)) (incMap j) (π j) e))
    [Algebra.IsAlgebraic K L]
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]
    (ground : IntermediateField K L) [FiniteDimensional K ground] :
    (-E 0 1 = 1 ∨ -E 0 1 = -1) ∧
    ∃ cutoff : ℕ, ∀ level : {N : ℕ // N ≠ 0},
    let N := level.val
    letI : NeZero N := ⟨level.property⟩
    ∃ (field : IntermediateField K L)
      (fin : FiniteDimensional K field) (normal : Normal K field),
    ground ≤ field ∧
    Module.finrank K field ≤ Module.finrank K (IntermediateField.normalClosure K ground L) *
      N ^ labelExponent I ∧
    IsColumnComposite G B N R ground field ∧
    let M := ↥field
    letI : NumberField M := towerNumberField K M
    letI : IsGalois K M := towerGalois K M
    letI : Fintype (M ≃ₐ[K] M) := Fintype.ofFinite _
    ∃ (Q : schemePoints G (Over.mk (fieldSpecMap K M)))
      (hQ : N • Q = restrictPoints G (fieldPointArrow K M) R)
      (β : killedBy N (schemePoints B (Over.mk (fieldSpecMap K M))) ≃+ ZMod N × ZMod N)
      (basis : killedBy N (schemePoints G (Over.mk (fieldSpecMap K M))) ≃+ TorsionCoords I N),
    ∀ (l : Nat.Primes), cutoff ≤ l.val → ∀ (hd : l.val ∣ N),
      (∀ d : CurveBetti W L, IsOpen (Set.range d.tate) →
       ∀ A : (Mat2 (ZMod l.val))ˣ, ∃ g : M ≃ₐ[K] M, ∀ X : PureCopies (ZMod N),
        (pureRepresentation N β g X).1.map (ZMod.castHom hd (ZMod l.val)) =
          A.val * X.1.map (ZMod.castHom hd (ZMod l.val)) ∧
        (pureRepresentation N β g X).2.map (ZMod.castHom hd (ZMod l.val)) =
          A.val * X.2.map (ZMod.castHom hd (ZMod l.val))) ∧
      ∃ hn : (n : ZMod l.val) ≠ 0,
      ∀ (u : I → ZMod l.val × ZMod l.val) (c : PairIndex I → ZMod l.val),
      ∃ g : M ≃ₐ[K] M,
        (∀ z : killedBy l.val (schemePoints B (Over.mk (fieldSpecMap K M))), g • z.val = z.val) ∧
        ∀ m Y, originalLabels I (n : ZMod l.val) hn (reduceRepresentation hd
          (columnProduct (columnLinear N _ Q hQ
            (fun g : M ≃ₐ[K] M => smul_extendPoints g R) basis)
            (pureRepresentation N β)) g ((originalLabels I (n : ZMod l.val) hn).symm (m,Y))) =
          (mOneAct ((-E 0 1 : ℤ) : ZMod l.val) (n : ZMod l.val) u c m,Y) := by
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

  have hb' : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) y, identify (g • y) = g • identify y :=
    fun l g y => hb g.val y
  have realize (l : Nat.Primes) := fibre_realization π incMap hex φ inj surj
    (fibreChange_comm identify (fun j => mapFieldPoints (L := L) (f j)) (hb' l)
      (fun (σ : weierstrassKernel W L l.val) j x => mapFieldPoints_smul (f j) σ.val x))
    (fun g y => (congrArg (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
       (schemeFibreEquiv_smul f arrow v sq (weierstrassKernel W L l.val) g y)).trans
         (fibreChange_smul identify (fun j => mapFieldPoints (L := L) (f j)) (hb' l)
           (fun (σ : weierstrassKernel W L l.val) j x => mapFieldPoints_smul (f j) σ.val x)
           g (schemeFibreEquiv f arrow v sq y)))
  refine uniform_marked_action W exp Λ hexp hinj exactness G B identify hb R n nonzero E skew unit P
    i p hi hp' he (fun l => (realize l).2.2.2.1) proj ho ?_ ground
  let div := divisionOfPeriods W exp Λ hexp hinj exactness
  let tower := markedDivisionTower W P div
  let start := markedDivisionTower_start W P div
  filter_upwards [frames] with l h
  obtain ⟨e,alt,comparison,weil,⟨D⟩⟩ := h
  obtain ⟨_,_,_,_,first,tor,act⟩ := realize l
  obtain ⟨pair,add,restrict,toric,equiv⟩ := sectionCharacter l.val (fun j => weierstrassBasePoint W L (P j))
    (fun j => schemePoints (S j) (Over.mk (fieldSpecMap K L))) (realizedComponent π φ)
    i p incMap π (tower l 0) (start l)
    (fun j => weierstrassKernel_base W L l.val (P j)) e first tor act inj hex
    (fun j => (D j).toRigidPull.sectionMap) (fun j => (D j).toRigidPull.right) (inc l)
    (fibreChange_comm identify (fun j => mapFieldPoints (L := L) (f j)) (hb' l)
      (fun (σ : weierstrassKernel W L l.val) j x => mapFieldPoints_smul (f j) σ.val x))
    weil (fun g j => (D j).toRigidPull.transport g)

  exact ⟨e,alt,comparison,weil,pair,add,restrict,toric,equiv⟩
#print axioms uniform_frame_action
end Q484.Height
