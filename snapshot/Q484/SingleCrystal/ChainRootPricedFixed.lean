import Q484.SingleCrystal.ChainRootPricedLayer
import Q484.SingleCrystal.ChainRootBettiKernel
import Q484.SingleCrystal.ChainRootFixed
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
  [Field K] [NumberField K] [Algebra K ℂ] {d : ℕ}
local notation "Lab" => Labels (upperMarks (I := I))
local notation "Idx" => I ⊕ (Bool × Fin 2)
local notation "Blk" => CurveBoxBlock I
local notation "WindowLabels" => (upperMarks (I:=I))
variable {Z : Over (Spec (.of K))} [GrpObj Z] [IsCommMonObj Z]
local instance (priority := 2000) pricedFixedDecidable {D : Type} [Field D] [Algebra K D] (T : IntermediateField K D) :
    DecidableEq (↥T) := Classical.typeDecidableEq _
theorem chainRootPricedFixed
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
           ∀ (g : D ≃ₐ[K] D) y, b₁ (g • y) = g • b₁ y) :
    ∀ (s₀ : ∀ i (j : upperMarks i), schemePoints M₁.A.variety (Over.mk (𝟙 (Spec (.of K)))) →
        schemePoints (H ⟨(i,j.val),j.property⟩) (Over.mk (𝟙 (Spec (.of K)))))
    (hs₀ : ∀ (i : I) (j : upperMarks i) b, markedGroundMap (f ⟨(i,j.val),j.property⟩) (s₀ i j b) = b)
    (z t : I → ℂ) (initial : ∀ i, restrictPoints M₁.E.total (fieldPointArrow K ℂ) (Rvec i) = D₁.expV (z i,t i)),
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
    (idx : Fin d ≃ Col I (PairIndex I))
    (cop : ¬p ∣ (level n))
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    (Q : (schemePoints Z (Over.mk (fieldSpecMap K (fields n)))))
    (fix : (fields n).fixingSubgroup ≤ divStabilizer K D (level n) (towerPoints K (fields n) D Z Q))
    (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (Λ quasi : Idx → ℤ × ℤ →+ ℂ)
    (blocks : ∀ i, manyNodeSplitOmega Ω₀ Ω i = twistPeriods (Λ i) (quasi i))
    (charts : Idx → EllipticChart Lab) (periods : Idx → FW.Periods)
    (data : ∀ i, WindowChart (charts i) (periods i) (Λ i) (quasi i) i (doubleGridCurve (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true)) i) (fields n))
    (imag : K) (g : Idx → K) (Y : ∀ i, Lab i → K)
    (hi : algebraMap K ℂ imag = Complex.I)
    (hg : ∀ i, algebraMap K ℂ (g i) = (charts i).g₂)
    (hY : ∀ i j, algebraMap K ℂ (Y i j) = (charts i).Y ((charts i).q i j))
    (u₀ : ∀ j x, (data (.inr (false,j))).u x = bettiPointCast (bettiComplexEq (markedShort (g₂ false) (g₃ false)) (fields n) D) (d₀.exp x))
    (u₁ : ∀ j x, (data (.inr (true,j))).u x = bettiPointCast (bettiComplexEq (markedShort (g₂ true) (g₃ true)) (fields n) D) (d₁.exp x))
    (um : ∀ i x, (data (.inl i)).u x = bettiPointCast (bettiComplexEq (markedShort (g₂ true) (g₃ true)) (fields n) D) (d₁.exp x))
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

    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum (fields n)) ∈ M₀.e ⁻¹ᵁ U K 2, pivotRatios M₀.e 2 z hy = ![x,y,1])



    (compat₁ : ∀ z x y h, φ₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum (fields n)) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])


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
    let units := fun (i : I) (j : upperMarks i) => markedCoordinate (markedGroundMap (f ⟨(i,j.val),j.property⟩)) ((chainRootKernelRestrict mul inc f zero ex).choose ⟨(i,j.val),j.property⟩) (s₀ i j) (hs₀ i j) (markedGroundMap (v ≫ Pi.π H ⟨(i,j.val),j.property⟩) P)
    let centerValue := groundCentre units D₁.S z t q
    (∃ S : ∀ i (j : upperMarks i), M₁.A.pointsOver (fields n) → schemePoints (H ⟨(i,j.val),j.property⟩) (Over.mk (fieldSpecMap K (fields n))),
      ∃ hs : ∀ i j b, πT i j (S i j b) = b,
      (∀ (g : (fields n) ≃ₐ[K] (fields n)) i j a, g • S i j a = S i j (g • a)) ∧
    (∀ i j a b, algebraMap (fields n) ℂ ((κ i j ⟨S i j a + S i j b - S i j (a+b), by
        change πT i j _ = 0
        rw [map_sub,map_add,hs,hs,hs,sub_self]⟩).toMul : (fields n)) = sigmaMultiply D₁.S (log (φ₁ a)) (log (φ₁ b)) (log (φ₁ (mark i j)))) ∧
      (∀ (i : I) (j : upperMarks i) a, restrictPoints (H ⟨(i,j.val),j.property⟩) (fieldPointArrow K (fields n)) (s₀ i j a) =
        S i j (restrictPoints M₁.A.variety (fieldPointArrow K (fields n)) a))) →
    ChainRootLayer (level n) β basis P₀ Q (fun x h c =>
      ∀ q' : ℕ, Fintype.card Blk*pole*q' ≤ (level n)^2 →
        Fintype.card Blk*(1+15*(∑ i, Fintype.card (WindowLabels i))+15*(∑ i, Fintype.card (WindowLabels i)))*q' ≤ (level n)^2 →
      ∃ Wref Wmov : WeierstrassCurve.Affine K,
      ChainNodeReal idx.symm charts Ω₀ Ω (twistLiftColumns z t) centerValue periods g Y imag P₀ x h c β₀ β
        Wref Wmov (IsScalarTower.toAlgHom ℚ (fields n) ℂ) q' (Fintype.card Blk + 15 * ∑ i, Fintype.card (WindowLabels i))
        scale Csample (receivingPlaces (fields n) place)) := by
  intro s₀ hs₀ z t initial
  let pr₀ := fun (i : I) (j : upperMarks i) => markedGroundMap (f ⟨(i,j.val),j.property⟩)
  let x₀ := fun (i : I) (j : upperMarks i) => markedGroundMap (v ≫ Pi.π H ⟨(i,j.val),j.property⟩) P
  obtain ⟨Csample,hsample,run⟩ := chainRootPricedLayer (d:=d) L M integral g₂ g₃ eq₂ eq₃
    M₀ M₁ Rvec m hm ind P f r v sq mul inc zero ex ord ground D₁ disc d₁ aff h exactness zeros ode
    p hpn family₀ family₁ b₁ hb₁ s₀ hs₀ z t initial
  refine ⟨Csample,hsample,?_⟩
  intro fields level _ d₀ b₀ hb₀ betaRef betaMov b matchB n _ _ _ _ _ _ _ _ _ scale idx cop place _ _ heq Q fix
  intro Ω₀ Ω Λ quasi blocks charts periods data imag g Y hi hg hY u₀ u₁ um per₀ per₁ perm mark markEq
  intro β₀ β basis result κF φ₀ φ₁ P₀ π πT liftT κ hp D₀ compat₀ compat₁ hΛ₀ hΛ₁ hq₀ hq₁ hz₀ hz₁ hzm ss
  intro s₀' s₁' x₀' x₁' y₀' y₁' qs ref u log hQ pole hpole hcard q units centerValue
  rintro ⟨S,hs,equiv,hμ,ts⟩
  have roots := chainRootFixed (fields n) (level n) _ fix (fun a => IsScalarTower.algebraMap_apply (fields n) D ℂ a)
  exact run scale idx cop place heq Q basis β₀ β Ω₀ Ω Λ quasi blocks d₀ b₀ φ₀ φ₁
    charts periods data imag g Y hi hg hY u₀ u₁ um per₀ per₁ perm mark markEq
    κF result.choose_spec.1 S hs result.choose_spec.2.2.choose_spec.choose_spec
    (fun g i j a _ _ _ => equiv g i j a) hp D₀ compat₀ compat₁ hΛ₀ hΛ₁ hq₀ hq₁ hz₀ hz₁ hzm ss
    s₀' s₁' x₀' x₁' y₀' y₁' qs hμ roots hQ pole hpole hcard (fun i j => ts i j (pr₀ i j (x₀ i j)))
#print axioms chainRootPricedFixed
end
end Q484.JointCrystal
