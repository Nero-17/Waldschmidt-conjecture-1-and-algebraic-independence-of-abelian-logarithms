import Q484.SingleCrystal.ChainRootActualBettiVector
import Q484.SingleCrystal.ChainRootFixed
open Q484.Division
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option synthInstance.maxSize 8192
open Q484.Readout
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine Q484.HeightGrid Q484.Height.SigmaPeriods
open Q484.Mixed Q484.Height.ComplexFactor Q484.FourierCut Q484.Crystal Q484.Upper
open scoped Classical
noncomputable section
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
attribute [local instance] modeLabelsFintype
open Q484.HeightFull Q484.Geometry Q484.AddSection Q484.AddGraph ManyNodeVectorModel

open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
attribute [local instance] weierstrassKernelAction
variable {I K L : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K]
    [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
    (M₀ M₁ : ManyNodeVectorModel K)
    {Z : Over (Spec (.of K))} [GrpObj Z] [IsCommMonObj Z]
    (P : schemePoints Z (Over.mk (𝟙 (Spec (.of K)))))
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
set_option quotPrecheck false
local notation "B" => (M₁.A.variety)
local notation "B₀" => (M₀.A.variety)
local notation "Lab" => Labels (upperMarks (I := I))

local notation "Idx" => I ⊕ (Bool × Fin 2)
open Q484.Height.MarkedUnit
open Q484.Local AlgebraicGeometry Q484.AddChange Q484.Projection.ProjectiveChart
variable (g₂₀ g₃₀ g₂₁ g₃₁ : K)
local notation "W₀" => (markedShort g₂₀ g₃₀)
local notation "W₁" => (markedShort g₂₁ g₃₁)
local instance (priority := 2000) decEqChainRootActualBettiFixedQ484 (T : IntermediateField K L) : DecidableEq (↥T) := Classical.typeDecidableEq _
theorem chainRootActualBettiFixed
    (d₀ : CurveBetti W₀ L) (d₁ : CurveBetti W₁ L)
    [IsGalois K L] [CharZero L]
    (M : ℕ → IntermediateField K L) (level : ℕ → ℕ) [∀ n, NeZero (level n)]
    (b₀ : schemePoints B₀ (Over.mk (fieldSpecMap K L)) ≃+ Point ((W₀).baseChange L))
    (b₁ : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point ((W₁).baseChange L))
    {H : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, H j ⟶ B)
    (r : Z ⟶ (∏ᶜ fun _ : I => B)) (v : Z ⟶ (∏ᶜ H))
    (sq : IsPullback r v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (H j)] [∀ j, IsCommMonObj (H j)] [∀ j, IsMonHom (f j)]
    [∀ k, IsMonHom (r ≫ Pi.π (fun _ : I => B) k)] [∀ j, IsMonHom (v ≫ Pi.π H j)]
    (betaRef : ∀ n, killedBy (level n) (schemePoints B₀ (Over.mk (fieldSpecMap K (M n)))) ≃+ ZMod (level n) × ZMod (level n))
    (betaMov : ∀ n, killedBy (level n) (schemePoints B (Over.mk (fieldSpecMap K (M n)))) ≃+ ZMod (level n) × ZMod (level n))
    (b : ∀ n, killedBy (level n) (schemePoints Z (Over.mk (fieldSpecMap K (M n)))) ≃+ TorsionCoords I (level n))
    [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]
    (mul : ∀ (R : Type) [CommRing R] [Algebra K R] (x y : Rˣ),
      schemeTorusPoints K R Unit (fun _ => x * y) =
        schemeTorusPoints K R Unit (fun _ => x) * schemeTorusPoints K R Unit (fun _ => y))
    (inc : ∀ j, schemeTorus K Unit ⟶ H j) [∀ j, IsMonHom (inc j)] [∀ j, Mono (inc j)]
    (zero : ∀ j, inc j ≫ f j = 1)
    (ex : ∀ j U (a : U ⟶ H j), a ≫ f j = 1 → ∃ b, b ≫ inc j = a)
    (matchB : let π := fun j => b₁.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
              let φ := (schemeFibreEquiv (L := L) f r v sq).trans
                (fibreChange b₁ (fun j => mapFieldPoints (L := L) (f j)))
              BettiMatch W₁ W₀ d₀ d₁ Z B B₀ (fun l => ↥(M l)) level b₀ b₁
                (realizedInjection π (fun j => curveTorusInjection L mul (inc j))
                  (fun j => curve_torus_exact mul (inc j) (f j) (zero j) (ex j) b₁) φ) (realizedProjection π φ) betaRef betaMov b)
    (hb₀ : letI := weierstrassAction W₀ L
           ∀ (g : L ≃ₐ[K] L) y, b₀ (g • y) = g • b₀ y)
    (hb₁ : letI := weierstrassAction W₁ L
           ∀ (g : L ≃ₐ[K] L) y, b₁ (g • y) = g • b₁ y)
    (n : ℕ) [Normal K (M n)] [IsGalois (M n) L] [NumberField (M n)]
    [aF : Algebra (M n) ℂ]
    [tower : @IsScalarTower (↥(M n)) L ℂ (inferInstance : Algebra (M n) L).toSMul (inferInstance : Algebra L ℂ).toSMul aF.toSMul]
    (Q : schemePoints Z (Over.mk (fieldSpecMap K (M n))))
    (fix : (M n).fixingSubgroup ≤ divStabilizer K L (level n) (towerPoints K (M n) L Z Q))
    [Algebra K ℂ] [tkF : @IsScalarTower K (↥(M n)) ℂ (inferInstance : Algebra K (M n)).toSMul aF.toSMul (inferInstance : Algebra K ℂ).toSMul]
    [tqF : @IsScalarTower ℚ (↥(M n)) ℂ (inferInstance : Algebra ℚ (M n)).toSMul aF.toSMul (inferInstance : Algebra ℚ ℂ).toSMul]
    (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ) (z t : I → ℂ)
    (Λ quasi : Idx → ℤ × ℤ →+ ℂ)
    (blocks : ∀ i, manyNodeSplitOmega Ω₀ Ω i = twistPeriods (Λ i) (quasi i))
    (charts : Idx → EllipticChart Lab) (periods : Idx → FW.Periods)
    (data : ∀ i, WindowChart (charts i) (periods i) (Λ i) (quasi i) i (doubleGridCurve W₀ W₁ i) (M n))
    (imag : K) (g₂ : Idx → K) (Y : ∀ i, Lab i → K)
    (hi : algebraMap K ℂ imag = Complex.I)
    (hg : ∀ i, algebraMap K ℂ (g₂ i) = (charts i).g₂)
    (hY : ∀ i j, algebraMap K ℂ (Y i j) = (charts i).Y ((charts i).q i j))
    (u₀ : ∀ j x, (data (.inr (false,j))).u x = bettiPointCast (bettiComplexEq W₀ (M n) L) (d₀.exp x))
    (u₁ : ∀ j x, (data (.inr (true,j))).u x = bettiPointCast (bettiComplexEq W₁ (M n) L) (d₁.exp x))
    (um : ∀ i x, (data (.inl i)).u x = bettiPointCast (bettiComplexEq W₁ (M n) L) (d₁.exp x))
    (per₀ : ∀ j, Λ (.inr (false,j)) = d₀.Λ)
    (per₁ : ∀ j, Λ (.inr (true,j)) = d₁.Λ)
    (perm : ∀ i, Λ (.inl i) = d₁.Λ)
    (marks : I → schemePoints M₁.A.variety (CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id (AlgebraicGeometry.Spec (.of K)))))
    (mark : ∀ i : I, upperMarks i → (M₁.A.pointsOver (M n)))
    (markEq : ∀ i j, mark i j = restrictPoints M₁.A.variety (fieldPointArrow K (M n)) (marks j.val))
    :
    let β₀ := betaRef n
    let β := betaMov n
    let basis := b n
    let result := chainRootBettiKernel W₁ W₀ d₀ d₁ M₀ M₁ Z (fun l => ↥(M l)) level b₀ b₁ f r v sq
      betaRef betaMov b mul inc zero ex matchB hb₀ hb₁ n
    let κF := result.choose
    let φ₀ := result.choose_spec.2.2.choose
    let φ₁ := result.choose_spec.2.2.choose_spec.choose
    let P₀ := restrictPoints Z (fieldPointArrow K (M n)) P
    let π := fun (i : I) => mapFieldPoints (L:=(M n)) (r ≫ Pi.π (fun _ : I => M₁.A.variety) i)
    
    let πT := fun (i : I) (j : upperMarks i) => mapFieldPoints (L:=(M n)) (f ⟨(i,j.val),j.property⟩)
    let liftT := fun (i : I) (j : upperMarks i) => mapFieldPoints (L:=(M n)) (v ≫ Pi.π H ⟨(i,j.val),j.property⟩)
    let κ := fun (i : I) (j : upperMarks i) => κF ⟨(i,j.val),j.property⟩
    ∀
    (hp : ∀ i j, complexPointEmbedding W₁ L (b₁ (towerPoints K (M n) L M₁.A.variety (mark i j))) =
      d₁.exp ((charts (.inl i)).q (.inl i) j))
    (D₀ : MarkedArchClassical M₀.E M₀.e M₀.s M₀.c g₂₀)

    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum (M n)) ∈ M₀.e ⁻¹ᵁ U K 2, pivotRatios M₀.e 2 z hy = ![x,y,1])


    (D₁ : MarkedArchClassical M₁.E M₁.e M₁.s M₁.c g₂₁)

    (compat₁ : ∀ z x y h, φ₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum (M n)) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])


    (hΛ₀ : d₀.Λ = D₀.Λ) (hΛ₁ : d₁.Λ = D₁.Λ)
    (hq₀ : ∀ j, quasi (.inr (false,j)) = D₀.quasi)
    (hq₁ : ∀ j, quasi (.inr (true,j)) = D₁.quasi)
    (hz₀ : ∀ j, (charts (.inr (false,j))).ζ = D₀.ζ)
    (hz₁ : ∀ j, (charts (.inr (true,j))).ζ = D₁.ζ)
    (hzm : ∀ i, (charts (.inl i)).ζ = D₁.ζ)
    (ss : ∀ i : I, (charts (.inl i)).S = D₁.S)
    (s₀' : (charts (.inr (false,0))).S = D₀.S)
    (s₁' : (charts (.inr (true,0))).S = D₁.S)
    (x₀' : (charts (.inr (false,0))).X = D₀.X)
    (x₁' : (charts (.inr (true,0))).X = D₁.X)
    (y₀' : (charts (.inr (false,0))).Y = D₀.Y)
    (y₁' : (charts (.inr (true,0))).Y = D₁.Y)
    (qs : ∀ i : I, quasi (.inl i) = D₁.quasi),
    let ref := (bettiPointCast (bettiComplexEq W₀ (M n) L)).toAddMonoidHom.comp d₀.exp
    let u := (bettiPointCast (bettiComplexEq W₁ (M n) L)).toAddMonoidHom.comp d₁.exp
    let log := fun a => Function.invFun u (complexPointEmbedding W₁ (M n) a)
    ∀
    (mult : ∀ i : I, upperMarks i → ℤ) (hmark : ∀ i j, mark i j = mult i j • π j.val P₀)
    (hQ : (level n) • Q = P₀),
    let pr₀ := fun (i : I) (j : upperMarks i) => markedGroundMap (f ⟨(i,j.val),j.property⟩)
    let κ₀ := fun (i : I) (j : upperMarks i) =>
      (chainRootKernelRestrict mul inc f zero ex).choose ⟨(i,j.val),j.property⟩
    let x₀ := fun (i : I) (j : upperMarks i) => markedGroundMap (v ≫ Pi.π H ⟨(i,j.val),j.property⟩) P
    let e := restrictPoints M₁.A.variety (fieldPointArrow K (M n))
    let tr := fun (i : I) (j : upperMarks i) => restrictPoints (H ⟨(i,j.val),j.property⟩) (fieldPointArrow K (M n))
    ∀ (s₀ : ∀ i (j : upperMarks i), schemePoints M₁.A.variety (Over.mk (𝟙 (Spec (.of K)))) →
        schemePoints (H ⟨(i,j.val),j.property⟩) (Over.mk (𝟙 (Spec (.of K)))))
    (hs₀ : ∀ i j b, pr₀ i j (s₀ i j b) = b)
    (R : I → M₁.E.points)
    (ord : ∀ i, addOrderOf (M₁.E.project _ (R i)) = 0)
    (ground : ∀ i, markedGroundMap (r ≫ Pi.π (fun _ : I => M₁.A.variety) i) P =
      M₁.E.project _ (R i))
    (initial : ∀ i, restrictPoints M₁.E.total (fieldPointArrow K ℂ) (R i) = D₁.expV (z i,t i))
    (good : ∀ x : (schemePoints Z (Over.mk (fieldSpecMap K (M n)))), (level n) • x = P₀ → (killedBy (level n) (schemePoints Z (Over.mk (fieldSpecMap K (M n)))) ≃+ TorsionCoords I (level n)) → Prop),

    let q := fun (i : I) (j : upperMarks i) => (charts (.inl i)).q (.inl i) j
    let units := fun i j => markedCoordinate (pr₀ i j) (κ₀ i j) (s₀ i j) (hs₀ i j) (x₀ i j)
    let centerValue := groundCentre units D₁.S z t q
    (∃ S : ∀ i (j : upperMarks i), M₁.A.pointsOver (M n) → schemePoints (H ⟨(i,j.val),j.property⟩) (Over.mk (fieldSpecMap K (M n))),
      ∃ hs : ∀ i j b, πT i j (S i j b) = b,
      (∀ (g : (M n) ≃ₐ[K] (M n)) i j a, g • S i j a = S i j (g • a)) ∧
    (∀ i j a b, algebraMap (M n) ℂ ((κ i j ⟨S i j a + S i j b - S i j (a+b), by
        change πT i j _ = 0
        rw [map_sub,map_add,hs,hs,hs,sub_self]⟩).toMul : (M n)) = sigmaMultiply D₁.S (log (φ₁ a)) (log (φ₁ b)) (log (φ₁ (mark i j)))) ∧
      (∀ i j a, tr i j (s₀ i j a) = S i j (e a))) →
    (∀
    (S : ∀ i (j : upperMarks i), M₁.A.pointsOver (M n) → (schemePoints (H ⟨(i,j.val),j.property⟩) (Over.mk (fieldSpecMap K (M n))))) (hs : ∀ i j b, πT i j (S i j b) = b)
    (equiv : ∀ (g : (M n) ≃ₐ[K] (M n)) i j a, g • S i j a = S i j (g • a))
    (ts : ∀ i j a, tr i j (s₀ i j a) = S i j (e a))
    (p : (schemePoints Z (Over.mk (fieldSpecMap K (M n)))) →+ (I → M₁.E.ambientPoints (M n)))
    (hpV : ∀ (g : (M n) ≃ₐ[K] (M n)) z i, p (g • z) i = g • p z i)
    (πeq : ∀ i a, π i a = M₁.E.project _ (p a i))
    (hR : ∀ i, p P₀ i = restrictPoints M₁.E.total (fieldPointArrow K (M n)) (R i)),
    ∀ (x : (schemePoints Z (Over.mk (fieldSpecMap K (M n))))) (h : (level n) • x = P₀) (c : killedBy (level n) (schemePoints Z (Over.mk (fieldSpecMap K (M n)))) ≃+ TorsionCoords I (level n)),
      (∀ i, complexPointEmbedding W₁ (M n) (φ₁ (π i x)) = u (z i / (level n))) → (∀ a, (c a).1 = (basis a).1) →
    let vec := vector M₀ M₁ β₀ β p
    let tor := fun (r : ZMod (level n)) z (_ : Fin 2 → M₀.A.pointsOver (M n)) (b : Fin 2 → M₁.A.pointsOver (M n)) =>
      hpMarkedTor πT κ S hs (fun i j => liftT i j) r z (fun _ => b)
    let z₀ := z
    let base := fun a i => π i a
    let A := periodForms ((modeColumns I).trans idx.symm)
      (manyNodeSplitPeriods idx.symm Ω₀ Ω (twistLiftColumns z t) centerValue) (columnFlip ∘ idx)
    let keep := manyNodeDoubleRows P₀ x h c β₀ β idx (manyNodeDoubleGood (A₀:=M₀.A.pointsOver (M n)) (N:=(level n)) base mark)
    let val := manyNodeDoubleRows P₀ x h c β₀ β idx
      (manyNodeDoublePhysical W₀ W₁ base mark φ₀ φ₁ vec tor)
    let grid := fun x j => (Q484.FourierCut.gridPoint (torsionEquiv d (level n) x) j : ℂ)
    (ChainDoubleInput P₀ x h c β₀ β idx Ω₀ Ω (twistLiftColumns z t) centerValue charts periods imag g₂ Y
      W₀ W₁ base mark φ₀ φ₁ vec tor (IsScalarTower.toAlgHom ℚ (M n) ℂ)) → good x h c) →
    ChainRootLayer (level n) β basis P₀ Q good := by
  intro β₀ β basis result κF φ₀ φ₁ P₀ π πT liftT κ hp
  intro D₀ compat₀ D₁ compat₁ hΛ₀ hΛ₁ hq₀ hq₁ hz₀ hz₁ hzm ss s₀' s₁' x₀' x₁' y₀' y₁' qs
  intro ref u log mult hmark hQ pr₀ κ₀ x₀ e tr s₀ hs₀ R ord ground initial good q units centerValue
  rintro ⟨S,hs,equiv,hμ,ts⟩ run
  have roots := chainRootFixed (M n) (level n) _ fix (fun z => IsScalarTower.algebraMap_apply (M n) L ℂ z)
  exact chainRootActualBettiVector M₀ M₁ P idx g₂₀ g₃₀ g₂₁ g₃₁ d₀ d₁ (fun l => ↥(M l)) level
    b₀ b₁ f r v sq betaRef betaMov b mul inc zero ex matchB hb₀ hb₁ n Q Ω₀ Ω z t Λ quasi blocks
    charts periods data imag g₂ Y hi hg hY u₀ u₁ um per₀ per₁ perm marks mark markEq S hs
    (fun g i j a _ _ _ => equiv g i j a) hp D₀ compat₀ D₁ compat₁ hΛ₀ hΛ₁ hq₀ hq₁ hz₀ hz₁ hzm
    ss s₀' s₁' x₀' x₁' y₀' y₁' qs hμ roots mult hmark hQ s₀ hs₀ (fun i j => ts i j _) R ord
    ground initial good (run S hs equiv ts)
#print axioms chainRootActualBettiFixed
end
end Q484.JointCrystal
