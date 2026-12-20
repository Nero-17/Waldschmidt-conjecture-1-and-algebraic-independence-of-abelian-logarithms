import Q484.JointCrystal.Entry75GroundRoots
import Q484.SingleCrystal.ChainPivotDescend
import Q484.SingleCrystal.ChainWindowDescend
import Q484.SingleCrystal.ChainNodeBettiPriced
import Q484.SingleCrystal.ChainRootBettiKernel
import Q484.SingleCrystal.ChainRootActualVector
import Q484.SingleCrystal.ChainRootActualSigmaPair

import Q484.SingleCrystal.ChainSigmaSectionGround
open Q484.Division Q484.AddGraph Q484.AddSection Q484.HeightGrid Finset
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

open NumberField IsDedekindDomain Q484.Height.MarkedUnit Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart
open scoped NumberField
set_option quotPrecheck false
variable {I K : Type} [LinearOrder I] [Fintype I] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  [Field K] [NumberField K] [Algebra K ℂ] 
local notation "Lab" => Labels (upperMarks (I := I))
local notation "Idx" => I ⊕ (Bool × Fin 2)
local notation "Blk" => CurveBoxBlock I
local notation "WindowLabels" => (upperMarks (I:=I))
variable {Z : Over (Spec (.of K))} [GrpObj Z] [IsCommMonObj Z] [LocallyOfFiniteType Z.hom]
local instance (priority := 2000) pricedSigmaDecidable {D : Type} [Field D] [Algebra K D] (T : IntermediateField K D) :
    DecidableEq (↥T) := Classical.typeDecidableEq _

attribute [local instance] WindowTorus.group WindowTorus.comm ActionMilneModel.hinc
theorem entry75SigmaAdapter (priced : ∀
    (L : Type) [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [IsAlgClosed L]
    (M : Bool → WeierstrassCurve K) [∀ i, (M i).IsElliptic]
    (integral : ∀ i, ‖algebraMap K L (M i).a₁‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₂‖ ≤ 1 ∧
      ‖algebraMap K L (M i).a₃‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₄‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₆‖ ≤ 1)
    (g₂ g₃ : Bool → K) (eq₂ : ∀ i, g₂ i = (M i).c₄/12) (eq₃ : ∀ i, g₃ i = (M i).c₆/216)
    (M₀ M₁ : ManyNodeVectorModel K) (Rvec : I → M₁.E.points)
    (m : ℤ) (hm : m ≠ 0) (ind : LinearIndependent ℤ (fun i => M₁.E.project _ (Rvec i)))
    {Z : Over (Spec (.of K))} [GrpObj Z] [IsCommMonObj Z]
    (P : schemePoints Z (Over.mk (𝟙 (Spec (.of K)))))
    {H : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, H j ⟶ M₁.A.variety)
    (r : Z ⟶ (∏ᶜ fun _ : I => M₁.A.variety)) (v : Z ⟶ (∏ᶜ H))
    (sq : IsPullback r v (fibreBaseArrow I M₁.A.variety) (fibreTupleArrow f))
    [∀ j, GrpObj (H j)] [∀ j, IsCommMonObj (H j)] [∀ j, IsMonHom (f j)]
    [∀ k, IsMonHom (r ≫ Pi.π (fun _ : I => M₁.A.variety) k)] [∀ j, IsMonHom (v ≫ Pi.π H j)]
    [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]
    (mul : ∀ (R : Type) [CommRing R] [Algebra K R] (x y : Rˣ),
      schemeTorusPoints K R Unit (fun _ => x * y) =
        schemeTorusPoints K R Unit (fun _ => x) * schemeTorusPoints K R Unit (fun _ => y))
    (inc : ∀ j, schemeTorus K Unit ⟶ H j) [∀ j, IsMonHom (inc j)] [∀ j, Mono (inc j)]
    (zero : ∀ j, inc j ≫ f j = 1)
    (ex : ∀ j U (a : U ⟶ H j), a ≫ f j = 1 → ∃ b, b ≫ inc j = a)
    (ord : ∀ i, addOrderOf (M₁.E.project _ (Rvec i)) = 0)
    (ground : ∀ i, markedGroundMap (r ≫ Pi.π (fun _ : I => M₁.A.variety) i) P =
      M₁.E.project _ (Rvec i))
    (D₁ : MarkedArchClassical M₁.E M₁.e M₁.s M₁.c (g₂ true))
    {A X Y ζ : ℂ → ℂ} (disc : SlopeDisc D₁.S A X Y ζ ⊤)
    {D : Type} [Field D] [Algebra K D] [IsGalois K D] [IsAlgClosed D] [CharZero D] [DecidableEq D]
    [Algebra D ℂ] [IsScalarTower K D ℂ]
    (d₁ : CurveBetti (markedShort (g₂ true) (g₃ true)) D)
    (aff : ∀ z, D₁.S z ≠ 0 → ∃ he, d₁.exp z = Point.some (X z) (Y z/2) he)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods D₁.S Λ quasi)
    (exactness : ∀ z, d₁.exp z = 0 ↔ ∃ a, Λ a = z)
    (zeros : ∀ z, D₁.S z = 0 ↔ d₁.exp z = 0)
    (ode : ∀ v, D₁.S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap K ℂ (g₂ true) / 2)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (hpn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (family₀ : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M₀.E M₀.e M₀.s M₀.c (g₂ false))
    (family₁ : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M₁.E M₁.e M₁.s M₁.c (g₂ true))
    (b₁ : M₁.A.pointsOver D ≃+ Point ((markedShort (g₂ true) (g₃ true)).baseChange D))
    (hb₁ : letI := weierstrassAction (markedShort (g₂ true) (g₃ true)) D
           ∀ (g : D ≃ₐ[K] D) y, b₁ (g • y) = g • b₁ y)
    (eqΛ : Λ = d₁.Λ)
    (k : ∀ j, (mapFieldPoints (L:=D) (f j)).ker ≃+ Additive Dˣ)
    (hl : ∀ j a, ((k j).symm a).val = curveTorusInjection D mul (inc j) a)
    (opens : ∀ j (a : M₁.A.variety.left), ∃ U : M₁.A.variety.left.Opens, a ∈ U ∧
      ∃ σ : openSource M₁.A.variety U ⟶ H j, σ ≫ f j = openArrow M₁.A.variety U)
    (sec : ∀ j, fieldRows M₁.A.variety D → fieldRows (H j) D)
    (right : ∀ j a, mapFieldPoints (f j) (sec j a) = a),
    let marks := fun i => m • M₁.E.project _ (Rvec i)
    let poleD := fun j : PairIndex I => restrictPoints M₁.A.variety (fieldPointArrow K D) (marks j.val.2)
    ∀ (ordinary : ∀ j (g : D ≃ₐ[K] D) a, a ≠ 0 → a ≠ poleD j → a ≠ -poleD j → g • sec j a = sec j (g • a))
    (exceptional : ∀ j a, a = 0 ∨ a = poleD j ∨ a = -poleD j →
      ∃ x, sec j a = restrictPoints (H j) (fieldPointArrow K D) x),
    let Log := fun a => Function.invFun d₁.exp (complexPointEmbedding (markedShort (g₂ true) (g₃ true)) D (b₁ a))
    (∀ j a c, algebraMap D ℂ ((k j ⟨sec j a + sec j c - sec j (a+c), by
      change mapFieldPoints (L:=D) (f j) _ = 0
      rw [map_sub,map_add,right,right,right,sub_self]⟩).toMul : D) =
      sigmaMultiply D₁.S (Log a) (Log c) (Log (poleD j))) →
    let pr₀ := fun (i : I) (j : upperMarks i) => markedGroundMap (f ⟨(i,j.val),j.property⟩)
    let κ₀ := fun (i : I) (j : upperMarks i) =>
      (chainRootKernelRestrict mul inc f zero ex).choose ⟨(i,j.val),j.property⟩
    let x₀ := fun (i : I) (j : upperMarks i) => markedGroundMap (v ≫ Pi.π H ⟨(i,j.val),j.property⟩) P
    ∃ s₀ : ∀ i (j : upperMarks i), schemePoints M₁.A.variety (Over.mk (𝟙 (Spec (.of K)))) →
        schemePoints (H ⟨(i,j.val),j.property⟩) (Over.mk (𝟙 (Spec (.of K)))),
    ∃ hs₀ : ∀ i j b, pr₀ i j (s₀ i j b) = b,
    ∀ (z t : I → ℂ) (initial : ∀ i, restrictPoints M₁.E.total (fieldPointArrow K ℂ) (Rvec i) = D₁.expV (z i,t i)),
    ∃ Csample : ℝ, 0 ≤ Csample ∧
    ∀ (fields : ℕ → IntermediateField K D) (level : ℕ → ℕ) [∀ n, NeZero (level n)]
    (d₀ : CurveBetti (markedShort (g₂ false) (g₃ false)) D)
    (b₀ : M₀.A.pointsOver D ≃+ Point (((markedShort (g₂ false) (g₃ false))).baseChange D))
    (hb₀ : letI := weierstrassAction (markedShort (g₂ false) (g₃ false)) D
           ∀ (g : D ≃ₐ[K] D) y, b₀ (g • y) = g • b₀ y)
    (betaRef : ∀ n, killedBy (level n) (schemePoints M₀.A.variety (Over.mk (fieldSpecMap K (fields n)))) ≃+ ZMod (level n) × ZMod (level n))
    (betaMov : ∀ n, killedBy (level n) (schemePoints M₁.A.variety (Over.mk (fieldSpecMap K (fields n)))) ≃+ ZMod (level n) × ZMod (level n))
    (b : ∀ n, killedBy (level n) (schemePoints Z (Over.mk (fieldSpecMap K (fields n)))) ≃+ TorsionCoords I (level n))
    (matchB : let π := fun j => b₁.toAddMonoidHom.comp (mapFieldPoints (L := D) (f j))
              let φ := (schemeFibreEquiv (L := D) f r v sq).trans
                (fibreChange b₁ (fun j => mapFieldPoints (L := D) (f j)))
              BettiMatch (markedShort (g₂ true) (g₃ true)) (markedShort (g₂ false) (g₃ false)) d₀ d₁ Z M₁.A.variety M₀.A.variety (fun n => ↥(fields n)) level b₀ b₁
                (realizedInjection π (fun j => curveTorusInjection D mul (inc j))
                  (fun j => curve_torus_exact mul (inc j) (f j) (zero j) (ex j) b₁) φ) (realizedProjection π φ) betaRef betaMov b)
    (n : ℕ) [NumberField (fields n)] [FiniteDimensional K (fields n)] [Normal K (fields n)] [IsGalois (fields n) D]
    [aF : Algebra (fields n) ℂ]
    [tower : @IsScalarTower (↥(fields n)) D ℂ (inferInstance : Algebra (fields n) D).toSMul (inferInstance : Algebra D ℂ).toSMul aF.toSMul]
    [tkF : @IsScalarTower K (↥(fields n)) ℂ (inferInstance : Algebra K (fields n)).toSMul aF.toSMul (inferInstance : Algebra K ℂ).toSMul]
    [tqF : @IsScalarTower ℚ (↥(fields n)) ℂ (inferInstance : Algebra ℚ (fields n)).toSMul aF.toSMul (inferInstance : Algebra ℚ ℂ).toSMul]
    [∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange (fields n)).IsElliptic]
    (scale : ℝ)
    (idx : Fin (Fintype.card (Col I (PairIndex I))) ≃ Col I (PairIndex I))
    (cop : ¬p ∣ (level n))
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    (Q : (schemePoints Z (Over.mk (fieldSpecMap K (fields n)))))
    (fix : (fields n).fixingSubgroup ≤ divStabilizer K D (level n) (towerPoints K (fields n) D Z Q))
    (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (Λ quasi : Idx → ℤ × ℤ →+ ℂ)
    (blocks : ∀ i, manyNodeSplitOmega Ω₀ Ω i = twistPeriods (Λ i) (quasi i))
    (charts : Idx → EllipticChart Lab) (periods : Idx → FW.Periods)
    (data : ∀ i, WindowChart (charts i) (periods i) (Λ i) (quasi i) i (doubleGridCurve (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true)) i) D)
    (imag : K) (g : Idx → K) (Y : ∀ i, Lab i → K)
    (hi : algebraMap K ℂ imag = Complex.I)
    (hg : ∀ i, algebraMap K ℂ (g i) = (charts i).g₂)
    (hY : ∀ i j, algebraMap K ℂ (Y i j) = (charts i).Y ((charts i).q i j))
    (u₀ : ∀ j x, (data (.inr (false,j))).u x = d₀.exp x)
    (u₁ : ∀ j x, (data (.inr (true,j))).u x = d₁.exp x)
    (um : ∀ i x, (data (.inl i)).u x = d₁.exp x)
    (per₀ : ∀ j, Λ (.inr (false,j)) = d₀.Λ)
    (per₁ : ∀ j, Λ (.inr (true,j)) = d₁.Λ)
    (perm : ∀ i, Λ (.inl i) = d₁.Λ)
    (mark : ∀ i : I, upperMarks i → (M₁.A.pointsOver (fields n)))
    (markEq : ∀ i j, mark i j = restrictPoints M₁.A.variety (fieldPointArrow K (fields n)) (m • M₁.E.project _ (Rvec j.val))),
    let β₀ := betaRef n
    let β := betaMov n
    let basis := b n
    let result := chainRootBettiKernel (markedShort (g₂ true) (g₃ true)) (markedShort (g₂ false) (g₃ false))
      d₀ d₁ M₀ M₁ Z (fun l => ↥(fields l)) level b₀ b₁ f r v sq betaRef betaMov b mul inc zero ex matchB hb₀ hb₁ n
    let κF := result.choose
    let φ₀ := result.choose_spec.2.2.choose
    let φ₁ := result.choose_spec.2.2.choose_spec.choose
    let P₀ := restrictPoints Z (fieldPointArrow K (fields n)) P
    let π := fun (i : I) => mapFieldPoints (L:=(fields n)) (r ≫ Pi.π (fun _ : I => M₁.A.variety) i)
    
    let πT := fun (i : I) (j : upperMarks i) => mapFieldPoints (L:=(fields n)) (f ⟨(i,j.val),j.property⟩)
    let liftT := fun (i : I) (j : upperMarks i) => mapFieldPoints (L:=(fields n)) (v ≫ Pi.π H ⟨(i,j.val),j.property⟩)
    let κ := fun (i : I) (j : upperMarks i) => κF ⟨(i,j.val),j.property⟩
    ∀
    (hp : ∀ i j, complexPointEmbedding (markedShort (g₂ true) (g₃ true)) D (b₁ (towerPoints K (fields n) D M₁.A.variety (mark i j))) =
      d₁.exp ((charts (.inl i)).q (.inl i) j))
    (D₀ : MarkedArchClassical M₀.E M₀.e M₀.s M₀.c (g₂ false))

    (compat₀ : ∀ z x y h, b₀ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum D) ∈ M₀.e ⁻¹ᵁ U K 2, pivotRatios M₀.e 2 z hy = ![x,y,1])



    (compat₁ : ∀ z x y h, b₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum D) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])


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
    let ref := (bettiPointCast (bettiComplexEq (markedShort (g₂ false) (g₃ false)) (fields n) D)).toAddMonoidHom.comp d₀.exp
    let u := (bettiPointCast (bettiComplexEq (markedShort (g₂ true) (g₃ true)) (fields n) D)).toAddMonoidHom.comp d₁.exp
    let log := fun a => Function.invFun u (complexPointEmbedding (markedShort (g₂ true) (g₃ true)) (fields n) a)
    ∀ (hQ : (level n) • Q = P₀),
    ∀ (pole : ℕ) (hpole : 1 ≤ pole)
    (hcard : ∀ i : I, Fintype.card (Option (Bool × upperMarks i)) ≤ pole),
    let q := fun (i : I) (j : upperMarks i) => (charts (.inl i)).q (.inl i) j
    let units := fun i j => markedCoordinate (pr₀ i j) (κ₀ i j) (s₀ i j) (hs₀ i j) (x₀ i j)
    let centerValue := groundCentre units D₁.S z t q
    ChainRootLayer (level n) β basis P₀ Q (fun x h c =>
      ∀ q' : ℕ, Fintype.card Blk*pole*q' ≤ (level n)^2 →
        Fintype.card Blk*(1+15*(∑ i, Fintype.card (WindowLabels i))+15*(∑ i, Fintype.card (WindowLabels i)))*q' ≤ (level n)^2 →
      ∃ Wref Wmov : WeierstrassCurve.Affine K,
      ChainNodeReal idx.symm charts Ω₀ Ω (twistLiftColumns z t) centerValue periods g Y imag P₀ x h c β₀ β
        Wref Wmov (IsScalarTower.toAlgHom ℚ (fields n) ℂ) q' (Fintype.card Blk + 15 * ∑ i, Fintype.card (WindowLabels i))
        scale Csample (receivingPlaces (fields n) place)))
    (L : Type) [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [IsAlgClosed L]
    (M : Bool → WeierstrassCurve K) [∀ i, (M i).IsElliptic]
    (integral : ∀ i, ‖algebraMap K L (M i).a₁‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₂‖ ≤ 1 ∧
      ‖algebraMap K L (M i).a₃‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₄‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₆‖ ≤ 1)
    (g₂ g₃ : Bool → K) (eq₂ : ∀ i, g₂ i = (M i).c₄/12) (eq₃ : ∀ i, g₃ i = (M i).c₆/216)
    (M₀ M₁ : ManyNodeVectorModel K) (Rvec : I → M₁.E.points)
    (m : ℤ) (hm : m ≠ 0) (ind : LinearIndependent ℤ (fun i => M₁.E.project _ (Rvec i)))
    (P : schemePoints Z (Over.mk (𝟙 (Spec (.of K)))))
    {H : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, H j ⟶ M₁.A.variety)
    (r : Z ⟶ (∏ᶜ fun _ : I => M₁.A.variety)) (v : Z ⟶ (∏ᶜ H))
    (sq : IsPullback r v (fibreBaseArrow I M₁.A.variety) (fibreTupleArrow f))
    [∀ j, GrpObj (H j)] [∀ j, IsCommMonObj (H j)] [∀ j, IsMonHom (f j)]
    [∀ k, IsMonHom (r ≫ Pi.π (fun _ : I => M₁.A.variety) k)] [∀ j, IsMonHom (v ≫ Pi.π H j)]
    (emb : M₁.A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion emb]
    (hemb : emb ≫ projection (Fin 3) K = M₁.A.variety.hom)
    (poles : PairIndex I → schemePoints M₁.A.variety (Over.mk (fieldSpecMap K ℂ)))
    (model : ∀ j, ActionMilneModel (f j) emb (poles j))
    (ord : ∀ i, addOrderOf (M₁.E.project _ (Rvec i)) = 0)
    (ground : ∀ i, markedGroundMap (r ≫ Pi.π (fun _ : I => M₁.A.variety) i) P =
      M₁.E.project _ (Rvec i))
    (D₁ : MarkedArchClassical M₁.E M₁.e M₁.s M₁.c (g₂ true))
    {A X Y ζ : ℂ → ℂ} (disc : SlopeDisc D₁.S A X Y ζ ⊤)
    {D : Type} [Field D] [Algebra K D] [IsGalois K D] [IsAlgClosed D] [CharZero D] [DecidableEq D]
    [Algebra D ℂ] [IsScalarTower K D ℂ]
    (d₁ : CurveBetti (markedShort (g₂ true) (g₃ true)) D)
    (aff : ∀ z, D₁.S z ≠ 0 → ∃ he, d₁.exp z = Point.some (X z) (Y z/2) he)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods D₁.S Λ quasi)
    (exactness : ∀ z, d₁.exp z = 0 ↔ ∃ a, Λ a = z)
    (zeros : ∀ z, D₁.S z = 0 ↔ d₁.exp z = 0)
    (ode : ∀ v, D₁.S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap K ℂ (g₂ true) / 2)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (hpn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (family₀ : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M₀.E M₀.e M₀.s M₀.c (g₂ false))
    (family₁ : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M₁.E M₁.e M₁.s M₁.c (g₂ true))
    (b₁ : M₁.A.pointsOver D ≃+ Point ((markedShort (g₂ true) (g₃ true)).baseChange D))
    (hb₁ : letI := weierstrassAction (markedShort (g₂ true) (g₃ true)) D
           ∀ (g : D ≃ₐ[K] D) y, b₁ (g • y) = g • b₁ y)
    (eqΛ : Λ = d₁.Λ)
    (d₀ : CurveBetti (markedShort (g₂ false) (g₃ false)) D)
    (b₀ : M₀.A.pointsOver D ≃+ Point (((markedShort (g₂ false) (g₃ false))).baseChange D))
    (hb₀ : letI := weierstrassAction (markedShort (g₂ false) (g₃ false)) D
           ∀ (g : D ≃ₐ[K] D) y, b₀ (g • y) = g • b₀ y)
    (c₀ : M₀.A.pointsOver ℂ ≃+ (((markedShort (g₂ false) (g₃ false)).baseChange D).baseChange ℂ).Point)
    (c₁ : M₁.A.pointsOver ℂ ≃+ (((markedShort (g₂ true) (g₃ true)).baseChange D).baseChange ℂ).Point)
    [∀ i, (markedShort (g₂ i) (g₃ i)).IsElliptic]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    {Gπ : Type*} [AddCommGroup Gπ] (chart : WindowTowerChart Gπ I)
    (imag : K) (g : Idx → K) (ys : ∀ i, Lab i → K)
    (pole : ℕ) (hpole : 1 ≤ pole) (hcard : ∀ i : I, Fintype.card (Option (Bool × upperMarks i)) ≤ pole) :
    let mul := curve_torus_multiplication K (WindowTorus.waveComult K)
    let inc := fun j => (show Q484.Mixed.schemeTorus K Unit ⟶ H j from (model j).inc)
    let charts := chart.chart
    let periods := chart.periods
    let lam := chart.Λ
    let eta := chart.η
    ∀
    (data : ∀ i, WindowChart (charts i) (periods i) (lam i) (eta i) i (doubleGridCurve (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true)) i) D)
    (hi : algebraMap K ℂ imag = Complex.I)
    (hg : ∀ i, algebraMap K ℂ (g i) = (charts i).g₂)
    (hY : ∀ i j, algebraMap K ℂ (ys i j) = (charts i).Y ((charts i).q i j))
    (u₀ : ∀ j x, (data (.inr (false,j))).u x = d₀.exp x)
    (u₁ : ∀ j x, (data (.inr (true,j))).u x = d₁.exp x)
    (um : ∀ i x, (data (.inl i)).u x = d₁.exp x)
    (per₀ : ∀ j, lam (.inr (false,j)) = d₀.Λ)
    (per₁ : ∀ j, lam (.inr (true,j)) = d₁.Λ)
    (perm : ∀ i, lam (.inl i) = d₁.Λ)
    (D₀ : MarkedArchClassical M₀.E M₀.e M₀.s M₀.c (g₂ false))

    (compat₀ : ∀ z x y h, b₀ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum D) ∈ M₀.e ⁻¹ᵁ U K 2, pivotRatios M₀.e 2 z hy = ![x,y,1])



    (compat₁ : ∀ z x y h, b₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum D) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])


    (hΛ₀ : d₀.Λ = D₀.Λ) (hΛ₁ : d₁.Λ = D₁.Λ)
    (hq₀ : ∀ j, eta (.inr (false,j)) = D₀.quasi)
    (hq₁ : ∀ j, eta (.inr (true,j)) = D₁.quasi)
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
    (qs : ∀ i : I, eta (.inl i) = D₁.quasi)
    (k : ∀ j, (mapFieldPoints (L:=D) (f j)).ker ≃+ Additive Dˣ)
    (hl : ∀ j a, ((k j).symm a).val = curveTorusInjection D mul (inc j) a)
    (sec : ∀ j, fieldRows M₁.A.variety D → fieldRows (H j) D)
    (right : ∀ j a, mapFieldPoints (f j) (sec j a) = a),
    let marks := fun i => m • M₁.E.project _ (Rvec i)
    let poleD := fun j : PairIndex I => restrictPoints M₁.A.variety (fieldPointArrow K D) (marks j.val.2)
    ∀ (ordinary : ∀ j (g : D ≃ₐ[K] D) a, a ≠ 0 → a ≠ poleD j → a ≠ -poleD j → g • sec j a = sec j (g • a))
    (exceptional : ∀ j a, a = 0 ∨ a = poleD j ∨ a = -poleD j →
      ∃ x, sec j a = restrictPoints (H j) (fieldPointArrow K D) x),
    let Log := fun a => Function.invFun d₁.exp (complexPointEmbedding (markedShort (g₂ true) (g₃ true)) D (b₁ a))
    (∀ j a c, algebraMap D ℂ ((k j ⟨sec j a + sec j c - sec j (a+c), by
      change mapFieldPoints (L:=D) (f j) _ = 0
      rw [map_sub,map_add,right,right,right,sub_self]⟩).toMul : D) =
      sigmaMultiply D₁.S (Log a) (Log c) (Log (poleD j))) →
    (∀ i (j : upperMarks i), complexPointEmbedding (markedShort (g₂ true) (g₃ true)) D (b₁ (poleD ⟨(i,j.val),j.property⟩)) =
      d₁.exp ((charts (.inl i)).q (.inl i) j)) →
    ∀ (z t : I → ℂ) (initial : ∀ i, restrictPoints M₁.E.total (fieldPointArrow K ℂ) (Rvec i) = D₁.expV (z i,t i)),
    ∃ (γ₀ : PairIndex I → ℂ) (Csample : ℝ), 0 ≤ Csample ∧
      entry75GroundData (markedShort (g₂ true) (g₃ true)) (markedShort (g₂ false) (g₃ false))
        ⟨M₀.A,b₀,c₀,d₀.exp,d₀.Λ,d₀.hexp,d₀.hinj,d₀.exactness⟩
        ⟨M₁.A,b₁,c₁,d₁.exp,d₁.Λ,d₁.hexp,d₁.hinj,d₁.exactness⟩
        Z P f r v sq emb hemb poles model place chart (twistLiftColumns z t) γ₀ g ys imag p Csample pole
        (1+15*(∑ i, Fintype.card (WindowLabels i))+15*(∑ i, Fintype.card (WindowLabels i)))
        (Fintype.card Blk + 15 * ∑ i, Fintype.card (WindowLabels i)) := by
  intro mul inc charts periods lam eta data hi hg hY u₀ u₁ um per₀ per₁ perm D₀ compat₀ compat₁ hΛ₀ hΛ₁ hq₀ hq₁ hz₀ hz₁ hzm ss
  intro s₀' s₁' x₀' x₁' y₀' y₁' qs k hl sec right marks poleD ordinary exceptional Log realize hp z t initial
  letI : ∀ j, Mono (inc j) := fun j => (windowMilneKernel (model j)).1
  letI : ∀ j, IsMonHom (inc j) := fun j => (model j).hinc
  let zero := fun j => (windowMilneKernel (model j)).2.1
  let ex := fun j => (windowMilneKernel (model j)).2.2
  obtain ⟨s₀,hs₀,run⟩ := priced L M integral g₂ g₃ eq₂ eq₃
    M₀ M₁ Rvec m hm ind P f r v sq mul inc zero ex ord ground D₁ disc d₁ aff h exactness zeros ode
    p hpn family₀ family₁ b₁ hb₁ eqΛ k hl (fun j => windowMilneSections (model j)) sec right ordinary exceptional realize
  obtain ⟨Csample,hsample,all⟩ := run z t initial
  let pr₀ := fun (i : I) (j : upperMarks i) => markedGroundMap (f ⟨(i,j.val),j.property⟩)
  let κ₀ := fun (i : I) (j : upperMarks i) =>
      (chainRootKernelRestrict mul inc f zero ex).choose ⟨(i,j.val),j.property⟩
  let x₀ := fun (i : I) (j : upperMarks i) => markedGroundMap (v ≫ Pi.π H ⟨(i,j.val),j.property⟩) P
  let units := fun i j => markedCoordinate (pr₀ i j) (κ₀ i j) (s₀ i j) (hs₀ i j) (x₀ i j)
  refine ⟨groundCentre units D₁.S z t (fun i j => (charts (.inl i)).q (.inl i) j),Csample,hsample,?_⟩
  unfold entry75GroundData
  intro _ _ fields level _ betaRef betaMov b matchB n _ _ _ scale cop Q fix hQ
  letI : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange (fields n)).IsElliptic := fun i => by
    change ((markedShort (g₂ i) (g₃ i)).map (algebraMap K (fields n))).IsElliptic
    exact ⟨by rw [WeierstrassCurve.map_Δ]; exact (markedShort (g₂ i) (g₃ i)).isUnit_Δ.map _⟩
  refine all fields level d₀ b₀ hb₀ betaRef betaMov b matchB n scale (Fintype.equivFin _).symm cop place heq Q fix
    chart.Ω₀ chart.Ω₁ lam eta chart.blocks charts periods data imag g ys hi hg hY u₀ u₁ um per₀ per₁ perm
    (fun i j => restrictPoints M₁.A.variety (fieldPointArrow K (fields n)) (marks j.val)) (fun _ _ => rfl)
    ?_ D₀ compat₀ compat₁ hΛ₀ hΛ₁ hq₀ hq₁ hz₀ hz₁ hzm ss s₀' s₁' x₀' x₁' y₀' y₁' qs hQ pole hpole hcard
  intro i j
  rw [chainSigmaGroundTower]
  exact hp i j

#print axioms entry75SigmaAdapter
end
end Q484.JointCrystal
