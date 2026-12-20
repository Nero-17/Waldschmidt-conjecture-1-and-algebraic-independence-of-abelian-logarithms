import Q484.HeightFull.ActionPoint
import Q484.HeightFull.ActionKummerEnd
import Q484.HeightFull.ActionPureCM
import Q484.HeightFull.ActionKummerBertrand
import Q484.HeightFull.ActionKummerOpen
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
  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] (A : AbelianVariety K)
local notation "B" => A.variety

local notation "El" => Point (W.baseChange L)
local notation "BaseCoord" => algebraicBettiBasis W L exp Λ hexp hinj exactness
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem uniform_original_action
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
    (sections : ∀ j, ∀ y : A.variety.left, ∃ U : A.variety.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ (S j).left, s ≫ (f j).left = U.ι)
    (kernel₁ : ∀ j, IsPullback (incl j) (lineBase _) (f j) 1)
    (mul : ∀ j (a b : Additive Lˣ), unitPoint K L Unit (fun _ => a+b) ≫ incl j =
      (unitPoint K L Unit (fun _ => a) ≫ incl j) * (unitPoint K L Unit (fun _ => b) ≫ incl j))
    (proj : ((fun k => identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) k)
      (restrictPoints G (fieldPointArrow K L) R)))) =
      fun j => weierstrassBasePoint W L (P j))

    (ind : LinearIndependent ℤ P)
    (classification :
      (∀ (d : A.pointsOver L →+ A.pointsOver L) (u : B ⟶ B),
        (∀ y, (d y).toMul = y.toMul ≫ u) → ∃ n : ℤ, ∀ y, d y = n • y) ∨
      ∃ (θ conjugation : El →+ El) (t d : ℤ), t^2 - 4*d ≠ 0 ∧
        (∀ y, θ (θ y) = t • θ y - d • y) ∧
        (∀ i, conjugation (weierstrassBasePoint W L (P i)) = weierstrassBasePoint W L (P i)) ∧
        (∀ y, conjugation (θ y) = t • conjugation y - θ (conjugation y)) ∧
        ∀ (f : A.pointsOver L →+ A.pointsOver L) (u : B ⟶ B),
          (∀ y, (f y).toMul = y.toMul ≫ u) →
          ∃ a c : ℤ, ∀ y, identify (f y) = a • identify y + c • θ (identify y))
    (H : AddSubgroup (I → El))
    (multiple : ∃ m : ℕ, 0 < m ∧ m • (fun i => weierstrassBasePoint W L (P i)) ∈ H)
    (maps : AddSubgroup ((I → El) →+ El))
    (projections : ∀ i, detectorProjection i ∈ maps)
    (rows : ∀ f ∈ maps, ∀ i, ∃ u : B ⟶ B,
      ∀ y : A.pointsOver L, (identify.symm (f (Pi.single i (identify y)))).toMul = y.toMul ≫ u)
    (complement : H ≠ ⊤ → ∃ (D : AddSubgroup (I → El)) (n : ℕ)
      (u : (I → El) →+ (H × D)), 0 < n ∧
      (∀ (a : H) (c : D), u ((a : I → El) + (c : I → El)) = n • (a,c)) ∧
      ∀ i : I, ((detectorProjection i).comp H.subtype).comp
        ((AddMonoidHom.fst H D).comp u) ∈ maps)
    (q : Nat.Primes → ℕ → I → El)
    (hq : ∀ l i, l.val • q l 0 i = weierstrassBasePoint W L (P i))
    (step : ∀ l n i, l.val • q l (n+1) i = q l n i)
    (relative : letI : TopologicalSpace El := ⊥
                ∃ V : Set (adelicTate I El), IsOpen V ∧
                  ((adelicKummerMap W L P q hq step).range : Set (adelicTate I El)) =
                    V ∩ {x | ∀ l n, x.val l n ∈ H})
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
    [IsGalois K L] [LocallyOfFiniteType G.hom]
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

  let x := fun i => identify.symm (weierstrassBasePoint W L (P i))
  have base : ∀ i, identify (x i) = weierstrassBasePoint W L (P i) :=
    fun i => identify.apply_symm_apply _
  have independence : markedEndIndependent A x := by
    rcases classification with nonCM | ⟨θ,c,t,d,disc,norm,fixed,conj,cm⟩
    · exact markedEndIndependent_of_nonCM W P ind A identify x base nonCM
    · exact markedEndIndependent_of_CM W P ind A identify x base θ c t d disc norm
        (fun i => by rw [base]; exact fixed i) conj cm
  let div := divisionOfPeriods W exp Λ hexp hinj exactness
  have full := marked_multiple_full A identify x independence H
    (by simpa only [base] using multiple) div maps projections rows complement
  have ho := markedDivisionTower_open_of_Bertrand W L P q hq step div H full relative
  exact uniform_point_action W exp Λ hexp hinj exactness G B f arrow v sq identify hb R n
    nonzero E skew unit P incl sections kernel₁ mul proj ho D rigid iso fi fp ρ nat quasi V legendre ground

#print axioms uniform_original_action
end Q484.Height
