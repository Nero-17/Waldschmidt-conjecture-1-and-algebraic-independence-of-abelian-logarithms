import Q484.HeightFull.ActionPrescribed
import Q484.HeightFull.ActionFrameSigma
open Q484.HeightGrid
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
theorem prescribed_sigma_action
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
    (quasi : ℤ × ℤ →+ ℂ)
    (sigma : ℂ → ℂ) (hs : SigmaPeriods sigma Λ quasi)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (aux X Y ζ : ℂ → ℂ) (d : SlopeDisc sigma aux X Y ζ ⊤)
    (aff : ∀ t, sigma t ≠ 0 → ∃ he, exp t = Point.some (X t) (Y t/2) he)
    (zeroes : ∀ z, sigma z = 0 ↔ exp z = 0)
    (log : Point (W.baseChange L) → ℂ)
    (law : ∀ a, exp (log a) = complexPointEmbedding W L a)
    (frame : ∀ j, fieldRows (S j) L → ℂ)
    (axis : ∀ j (m : Additive Lˣ), frame j (Additive.ofMul (unitPoint K L Unit (fun _ => m) ≫ incl j)) =
      algebraMap L ℂ (m.toMul : L))
    (product : ∀ j y z, frame j (y+z) = frame j y * frame j z *
      sigmaMultiply sigma (log (identify (mapFieldPoints (f j) y)))
        (log (identify (mapFieldPoints (f j) z))) (log (weierstrassBasePoint W L (P j.val.2))))
    (bad : ∀ _ : PairIndex I, Set (Point (W.baseChange L))) (fin : ∀ j, (bad j).Finite)
    (s : ∀ j, Point (W.baseChange L) → fieldRows (S j) L)
    (section₁ : ∀ j a, a ∉ bad j → identify (mapFieldPoints (f j) (s j a)) = a)
    (natural : ∀ (l : Nat.Primes) (σ : weierstrassKernel W L l.val) j a,
      a ∉ bad j → σ • a ∉ bad j → σ • s j a = s j (σ • a))
    (formula : ∀ j a, a ∉ bad j → frame j (s j a) = 1)
    (oriented : Λ (1,0) * quasi (0,1) - Λ (0,1) * quasi (1,0) =
      2 * Real.pi * Complex.I)
    [Algebra.IsAlgebraic K L]
    [IsGalois K L] :
    (-actionBasisJ 0 1 = 1 ∨ -actionBasisJ 0 1 = -1) ∧
    ∃ (incMap : ∀ j, Additive Lˣ →+ fieldRows (S j) L)
      (hex : ∀ j y, identify (mapFieldPoints (L := L) (f j) y) = 0 ↔ ∃ z, incMap j z = y),
    (∀ j z, (incMap j z).toMul = unitPoint K L Unit (fun _ => z) ≫ incl j) ∧
    let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
      (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
    let i := realizedInjection π incMap hex φ
    let p := realizedProjection π φ
    let ha := torsionCountOfPeriods W exp Λ hexp hinj exactness
    ∀ᶠ l : Nat.Primes in cofinite, ∀ (M : Type) [Field M] [Algebra K M] [Algebra M L]
      [IsScalarTower K M L] [Normal K M] (N : ℕ) [NeZero N] (hd : l.val ∣ N)
      (Q : schemePoints G (Over.mk (fieldSpecMap K M)))
      (hQ : N • Q = restrictPoints G (fieldPointArrow K M) (n • R))
      (onto : Function.Surjective (torsionProjection N (towerPoints K M L G)))
    (β : killedBy N (schemePoints B (Over.mk (fieldSpecMap K M))) ≃+ ZMod N × ZMod N)
    (b : killedBy N (schemePoints G (Over.mk (fieldSpecMap K M))) ≃+ TorsionCoords I N)
    (hbetti : ∀ z, (b z).1 = coordinateKilledBy N I (BaseCoord N (NeZero.ne N) (ha _ (NeZero.ne N)))
      (torsionProjection N p (torsionProjection N (towerPoints K M L G) z)))
    (ktor : ∀ z w, torsionProjection N (towerPoints K M L G) z = torsionProjection N i w →
      (b z).2 = coordinateKilledBy N (PairIndex I) (canonicalBettiRoot L N (NeZero.ne N)) w),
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
        ∀ m Y, columnSplit I l.val (reduceRepresentation hd
          (columnProduct (columnLinear N _ Q hQ
            (fun g : M ≃ₐ[K] M => smul_extendPoints g (n • R)) b)
            (pureRepresentation N β)) g ((columnSplit I l.val).symm (m,Y))) =
          (mOneAct ((-actionBasisJ 0 1 : ℤ) : ZMod l.val) (n : ZMod l.val) u c m,Y) := by

  obtain ⟨D,rigid,iso,fi,fp,ρ,nat,V,legendre⟩ :=
    action_sigma_data W exp Λ hexp hinj exactness B f identify (fun l g y => hb g.val y)
      P incl sections kernel₁ mul quasi sigma hs h₁ h₂ h₃ aux X Y ζ d aff zeroes log law
      frame axis product bad fin s section₁ natural formula oriented
  exact prescribed_original_action W exp Λ hexp hinj exactness G A f arrow v sq identify hb
    R n nonzero actionBasisJ actionBasisJ_skew actionBasisJ_unit P incl sections kernel₁ mul
    proj ind classification H multiple maps projections rows complement q hq step relative
    D rigid iso fi fp ρ nat quasi V legendre

#print axioms prescribed_sigma_action
end Q484.Height
