import Q484.HeightFull.ActionRigid
import Q484.HeightFull.ActionFrame
import Q484.HeightFull.ActionPure
import Q484.HeightFull.SingleKernel
open Q484.JointCrystal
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
theorem uniform_point_action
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
    (D : PointBiextension El L)
    (rigid : ∀ h z, D.trivial (D.sum 0 0 0 h z) =
      D.trivial z.val.1 + D.trivial z.val.2)
    (iso : ∀ j : PairIndex I, D.H (weierstrassBasePoint W L (P j.val.2)) ≃+ fieldRows (S j) L)
    (fi : ∀ j m, (iso j (D.j _ m)).toMul = unitPoint K L Unit (fun _ => m) ≫ incl j)
    (fp : ∀ j y, identify (mapFieldPoints (f j) (iso j y)) = D.π _ y)
    (ρ : ∀ l : Nat.Primes, D.Transport (weierstrassKernel W L l.val))
    (nat : ∀ (l : Nat.Primes) (g : weierstrassKernel W L l.val) (j : PairIndex I)
      (q : PullIndex l.val (weierstrassBasePoint W L (P j.val.2))) (y : D.H q.val),
      iso j (D.power l.val _ _ (pullIndexTranslate l.val _
        (weierstrassKernel_base W L l.val (P j.val.2)) g q).property ((ρ l).act g _ y)) =
      g • iso j (D.power l.val _ _ q.property y))
    (quasi : ℤ × ℤ →+ ℂ)
    (V : D.Coordinates (complexPointEmbedding W L) exp Λ quasi)
    (legendre : quasi (1,0) * Λ (0,1) - quasi (0,1) * Λ (1,0) =
      2 * Real.pi * Complex.I * E 0 1)
    [Algebra.IsAlgebraic K L]
    [IsGalois K L] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]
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
      ((actionPureBetti W exp Λ hexp hinj exactness).tate.range.FiniteIndex →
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
  choose incMap hi surj inj hex inc using fun j =>
    single_kernel_fields W identify (f j) (sections j) (incl j) _ (kernel₁ j) (mul j)

  have frames := action_point_frames W exp Λ hexp hinj exactness B f identify E P incl D rigid iso fi fp
    ρ nat quasi V legendre incMap hi inj hex
  obtain ⟨sign,cutoff,all⟩ := uniform_frame_action W exp Λ hexp hinj exactness G B f arrow v sq
    identify hb R n nonzero E skew unit P incMap surj inj hex (fun l g j => inc j l g) proj ho frames ground
  refine ⟨sign,cutoff,?_⟩
  intro level
  obtain ⟨F,fin,normal,le,bound,model,rest⟩ := all level
  refine ⟨F,fin,normal,le,bound,model,?_⟩
  obtain ⟨Q,hQ,β,basis,acts⟩ := rest
  refine ⟨Q,hQ,β,basis,?_⟩
  intro l hl hd
  obtain ⟨pure,marked⟩ := acts l hl hd
  exact ⟨fun index => pure _ (actionPureOpen W exp Λ hexp hinj exactness index),marked⟩

#print axioms uniform_point_action
end Q484.Height
