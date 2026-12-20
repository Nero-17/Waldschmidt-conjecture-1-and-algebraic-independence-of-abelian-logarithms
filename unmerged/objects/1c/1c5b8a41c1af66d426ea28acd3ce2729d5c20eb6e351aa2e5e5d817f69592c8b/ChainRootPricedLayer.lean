import Q484.SingleCrystal.ChainRootActualVector
import Q484.SingleCrystal.ChainNodeBettiPriced
import Q484.SingleCrystal.ChainRootTowerMaps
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
set_option backward.isDefEq.respectTransparency false
attribute [local instance] modeLabelsFintype
open Q484.HeightFull Q484.Geometry Q484.AddSection Q484.AddGraph ManyNodeVectorModel

open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra

open NumberField IsDedekindDomain Q484.Height.MarkedUnit Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart
open Q484.Division Q484.AddGraph Q484.AddSection Q484.HeightGrid Finset
open scoped NumberField
set_option quotPrecheck false
variable {I K : Type} [LinearOrder I] [Fintype I] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  [Field K] [NumberField K] [Algebra K ℂ] {d : ℕ}
local notation "Lab" => Labels (upperMarks (I := I))
local notation "Idx" => I ⊕ (Bool × Fin 2)
local notation "Blk" => CurveBoxBlock I
local notation "WindowLabels" => (upperMarks (I:=I))
variable {Z : Over (Spec (.of K))} [GrpObj Z] [IsCommMonObj Z]
def chainRootSectionCommutes {U V X Y : Type} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup X] [AddCommGroup Y] (tr : U →+ V) (s : X → U) (pr : U →+ X)
    (x : U) (sec : Y → V) (e : X →+ Y) : Prop :=
  tr (s (pr x)) = sec (e (pr x))
set_option autoImplicit false
set_option Elab.async false in
theorem chainRootPricedLayer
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
    {D : Type} [Field D] [Algebra K D] [IsGalois K D] [DecidableEq D]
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
    let pr₀ := fun (i : I) (j : upperMarks i) => markedGroundMap (f ⟨(i,j.val),j.property⟩)
    let κ₀ := fun (i : I) (j : upperMarks i) =>
      (chainRootKernelRestrict mul inc f zero ex).choose ⟨(i,j.val),j.property⟩
    let x₀ := fun (i : I) (j : upperMarks i) => markedGroundMap (v ≫ Pi.π H ⟨(i,j.val),j.property⟩) P
    ∀ (s₀ : ∀ i (j : upperMarks i), schemePoints M₁.A.variety (Over.mk (𝟙 (Spec (.of K)))) →
        schemePoints (H ⟨(i,j.val),j.property⟩) (Over.mk (𝟙 (Spec (.of K)))))
    (hs₀ : ∀ i j b, pr₀ i j (s₀ i j b) = b)
    (z t : I → ℂ) (initial : ∀ i, restrictPoints M₁.E.total (fieldPointArrow K ℂ) (Rvec i) = D₁.expV (z i,t i)),
    ∃ Csample : ℝ, 0 ≤ Csample ∧
    ∀ {F : Type} [Field F] [NumberField F] [Algebra K F] [FiniteDimensional K F] [Algebra F ℂ]
      [IsScalarTower K F ℂ] [Algebra F D] [IsScalarTower K F D] [IsGalois F D] [IsScalarTower F D ℂ]
      [Normal K F] [IsScalarTower ℚ F ℂ] [∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).IsElliptic]
      {N : ℕ} [NeZero N] (scale : ℝ)
    (idx : Fin d ≃ Col I (PairIndex I))
    (cop : ¬p ∣ N)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    (Q : (schemePoints Z (Over.mk (fieldSpecMap K F))))
    (basis : killedBy N (schemePoints Z (Over.mk (fieldSpecMap K F))) ≃+ TorsionCoords I N)
    (β₀ : killedBy N (M₀.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (β : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (Λ quasi : Idx → ℤ × ℤ →+ ℂ)
    (blocks : ∀ i, manyNodeSplitOmega Ω₀ Ω i = twistPeriods (Λ i) (quasi i))
    (d₀ : CurveBetti (markedShort (g₂ false) (g₃ false)) D)
    (b₀ : M₀.A.pointsOver D ≃+ Point (((markedShort (g₂ false) (g₃ false))).baseChange D))
    (φ₀ : (M₀.A.pointsOver F) →+ Point (((markedShort (g₂ false) (g₃ false))).baseChange F)) (φ₁ : (M₁.A.pointsOver F) →+ Point (((markedShort (g₂ true) (g₃ true))).baseChange F))
    (charts : Idx → EllipticChart Lab) (periods : Idx → FW.Periods)
    (data : ∀ i, WindowChart (charts i) (periods i) (Λ i) (quasi i) i (doubleGridCurve (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true)) i) F)
    (imag : K) (g : Idx → K) (Y : ∀ i, Lab i → K)
    (hi : algebraMap K ℂ imag = Complex.I)
    (hg : ∀ i, algebraMap K ℂ (g i) = (charts i).g₂)
    (hY : ∀ i j, algebraMap K ℂ (Y i j) = (charts i).Y ((charts i).q i j))
    (u₀ : ∀ j x, (data (.inr (false,j))).u x = bettiPointCast (bettiComplexEq (markedShort (g₂ false) (g₃ false)) F D) (d₀.exp x))
    (u₁ : ∀ j x, (data (.inr (true,j))).u x = bettiPointCast (bettiComplexEq (markedShort (g₂ true) (g₃ true)) F D) (d₁.exp x))
    (um : ∀ i x, (data (.inl i)).u x = bettiPointCast (bettiComplexEq (markedShort (g₂ true) (g₃ true)) F D) (d₁.exp x))
    (per₀ : ∀ j, Λ (.inr (false,j)) = d₀.Λ)
    (per₁ : ∀ j, Λ (.inr (true,j)) = d₁.Λ)
    (perm : ∀ i, Λ (.inl i) = d₁.Λ)
    (mark : ∀ i : I, upperMarks i → (M₁.A.pointsOver F))
    (markEq : ∀ i j, mark i j = restrictPoints M₁.A.variety (fieldPointArrow K F) (m • M₁.E.project _ (Rvec j.val))),
    let P₀ := restrictPoints Z (fieldPointArrow K F) P
    let π : I → schemePoints Z (Over.mk (fieldSpecMap K F)) →+ M₁.A.pointsOver F :=
      fun (i : I) => mapFieldPoints (L:=F) (r ≫ Pi.π (fun _ : I => M₁.A.variety) i)
    
    let πT := fun (i : I) (j : upperMarks i) => mapFieldPoints (L:=F) (f ⟨(i,j.val),j.property⟩)
    let liftT := fun (i : I) (j : upperMarks i) => mapFieldPoints (L:=F) (v ≫ Pi.π H ⟨(i,j.val),j.property⟩)
    ∀
    (κF : ∀ j, (mapFieldPoints (L:=F) (f j)).ker ≃+ Additive Fˣ)
    (hk : ∀ j a, ((κF j).symm a).val = curveTorusInjection F mul (inc j) a),
    let κ := fun (i : I) (j : upperMarks i) => κF ⟨(i,j.val),j.property⟩
    ∀
    (S : ∀ i (j : upperMarks i), M₁.A.pointsOver F → (schemePoints (H ⟨(i,j.val),j.property⟩) (Over.mk (fieldSpecMap K F)))) (hs : ∀ i j b, πT i j (S i j b) = b)

    (betti : ChainBettiAt (Tor:=fun (i : I) (j : upperMarks i) => schemePoints (H ⟨(i,j.val),j.property⟩) (Over.mk (fieldSpecMap K F))) M₀ M₁ basis β₀ β (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true)) π d₀ d₁ b₀ b₁ φ₀ φ₁ πT κ liftT)


    (section_map : ∀ (g : F ≃ₐ[K] F) i j b, b ≠ 0 → b ≠ mark i j → b ≠ -mark i j →
      g • S i j b = S i j (g • b))
    (hp : ∀ i j, complexPointEmbedding (markedShort (g₂ true) (g₃ true)) D (b₁ (towerPoints K F D M₁.A.variety (mark i j))) =
      d₁.exp ((charts (.inl i)).q (.inl i) j))
    (D₀ : MarkedArchClassical M₀.E M₀.e M₀.s M₀.c (g₂ false))

    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₀.e ⁻¹ᵁ U K 2, pivotRatios M₀.e 2 z hy = ![x,y,1])



    (compat₁ : ∀ z x y h, φ₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])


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
    let ref := (bettiPointCast (bettiComplexEq (markedShort (g₂ false) (g₃ false)) F D)).toAddMonoidHom.comp d₀.exp
    let u := (bettiPointCast (bettiComplexEq (markedShort (g₂ true) (g₃ true)) F D)).toAddMonoidHom.comp d₁.exp
    let log := fun a => Function.invFun u (complexPointEmbedding (markedShort (g₂ true) (g₃ true)) F a)
    ∀ (hμ : ∀ i j a b, algebraMap F ℂ ((κ i j ⟨S i j a + S i j b - S i j (a+b), by
        change πT i j _ = 0
        rw [map_sub,map_add,hs,hs,hs,sub_self]⟩).toMul : F) = sigmaMultiply D₁.S (log (φ₁ a)) (log (φ₁ b)) (log (φ₁ (mark i j))))
    (roots : ∃ root : ZMod N ≃+ killedBy N (Additive Fˣ),
      algebraMap F ℂ ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / N))
    (hQ : N • Q = P₀),
    let e : M₁.A.points →+ M₁.A.pointsOver F := restrictPoints M₁.A.variety (fieldPointArrow K F)
    let tr : ∀ (i : I) (j : upperMarks i), schemePoints (H ⟨(i,j.val),j.property⟩) (Over.mk (𝟙 (Spec (.of K)))) →+ schemePoints (H ⟨(i,j.val),j.property⟩) (Over.mk (fieldSpecMap K F)) := fun (i : I) (j : upperMarks i) => restrictPoints (H ⟨(i,j.val),j.property⟩) (fieldPointArrow K F)
    ∀ (pole : ℕ) (hpole : 1 ≤ pole)
    (hcard : ∀ i : I, Fintype.card (Option (Bool × upperMarks i)) ≤ pole)
    (ts : ∀ (i : I) (j : upperMarks i), chainRootSectionCommutes (tr i j) (s₀ i j) (pr₀ i j) (x₀ i j) (S i j) e),
    let q := fun (i : I) (j : upperMarks i) => (charts (.inl i)).q (.inl i) j
    let units := fun i j => markedCoordinate (pr₀ i j) (κ₀ i j) (s₀ i j) (hs₀ i j) (x₀ i j)
    let centerValue := groundCentre units D₁.S z t q
    ChainRootLayer N β basis P₀ Q (fun x h c =>
      ∀ q' : ℕ, Fintype.card Blk*pole*q' ≤ N^2 →
        Fintype.card Blk*(1+15*(∑ i, Fintype.card (WindowLabels i))+15*(∑ i, Fintype.card (WindowLabels i)))*q' ≤ N^2 →
      ∃ Wref Wmov : WeierstrassCurve.Affine K,
      ChainNodeReal idx.symm charts Ω₀ Ω (twistLiftColumns z t) centerValue periods g Y imag P₀ x h c β₀ β
        Wref Wmov (IsScalarTower.toAlgHom ℚ F ℂ) q' (Fintype.card Blk + 15 * ∑ i, Fintype.card (WindowLabels i))
        scale Csample (receivingPlaces F place)) := by
  intro pr₀ κ₀ x₀ s₀ hs₀ z t initial
  have prices := chainNodeBettiPriced (I:=I) (d:=d) L M integral g₂ g₃ eq₂ eq₃ M₀ M₁ Rvec m hm ind
    (fun (i : I) (j : upperMarks i) => schemePoints (H ⟨(i,j.val),j.property⟩) (Over.mk (𝟙 (Spec (.of K)))))
    pr₀ κ₀ s₀ hs₀ x₀ disc d₁ aff h exactness zeros ode p hpn family₀ family₁ b₁ hb₁
  let Csample := prices.choose
  run_tac
    let ctx ← Lean.getLCtx
    let tgt ← Lean.Elab.Tactic.getMainTarget
    let mut found := #[]
    let mut out := ""
    for _ in [:12] do
      let bad := fun (e : Lean.Expr) => e.isFVar && (ctx.find? e.fvarId!).isNone && !(found.contains e.fvarId!)
      let some v := tgt.find? bad | break
      found := found.push v.fvarId!
      let mut expr := tgt
      let mut path := ""
      for _ in [:500] do
        expr := expr.consumeMData
        if expr.isApp && (expr.appArg!.find? (· == v)).isSome then expr := expr.appArg!
        else if expr.isApp && (expr.appFn!.find? (· == v)).isSome then expr := expr.appFn!
        else if let .letE n t val b _ := expr then
          path := path ++ " " ++ n.toString
          expr := if (t.find? (· == v)).isSome then t else if (val.find? (· == v)).isSome then val else b
        else if expr.isLambda || expr.isForall then
          path := path ++ " " ++ expr.bindingName!.toString
          if (expr.bindingDomain!.find? (· == v)).isSome then expr := expr.bindingDomain!
          else expr := expr.bindingBody!
        else break
      out := out ++ " | " ++ (path.takeEnd 45).toString
    Lean.logError m!"{out}"
  refine ⟨Csample,prices.choose_spec.1,?_⟩
  intro F _ _ _ _ _ _ _ _ _ _ _ _ _ N _ scale idx cop place _ _ heq Q basis β₀ β Ω₀ Ω Λ quasi blocks d₀ b₀ φ₀ φ₁
    charts periods data imag g Y hi hg hY u₀ u₁ um per₀ per₁ perm mark markEq P₀ π πT liftT κF hk κ S hs betti section_map hp
    D₀ compat₀ compat₁ hΛ₀ hΛ₁ hq₀ hq₁ hz₀ hz₁ hzm ss s₀' s₁' x₀' x₁' y₀' y₁' qs ref u log hμ roots hQ e tr pole hpole hcard ts q units centerValue
  have hmark : ∀ i j, mark i j = m • π j.val P₀ := by
    intro i j
    rw [markEq,map_zsmul,← ground]
    exact congrArg (m • ·) (markedOrbitNatural F (r ≫ Pi.π (fun _ : I => M₁.A.variety) j.val) P).symm
  obtain ⟨pr,tx,tp,tk⟩ := chainRootTowerMaps (F:=F) P f r v sq mul inc zero ex κF hk
  refine chainRootActualVector M₀ M₁ P Q basis idx (g₂ false) (g₃ false) (g₂ true) (g₃ true) f r v sq mul inc zero ex β₀ β Ω₀ Ω z t Λ quasi blocks
    d₀ d₁ b₀ b₁ φ₀ φ₁ charts periods data imag g Y hi hg hY
    u₀ u₁ um per₀ per₁ perm (fun i => m • M₁.E.project _ (Rvec i)) mark markEq κF hk S hs betti section_map hp
    D₀ compat₀ D₁ compat₁ hΛ₀ hΛ₁ hq₀ hq₁ hz₀ hz₁ hzm ss s₀' s₁' x₀' x₁' y₀' y₁' qs
    hμ roots (fun _ _ => m) hmark hQ s₀ hs₀ ts Rvec ord ground initial
    (fun x h c =>
      ∀ q' : ℕ, Fintype.card Blk*pole*q' ≤ N^2 →
        Fintype.card Blk*(1+15*(∑ i, Fintype.card (WindowLabels i))+15*(∑ i, Fintype.card (WindowLabels i)))*q' ≤ N^2 →
      ∃ Wref Wmov : WeierstrassCurve.Affine K,
      ChainNodeReal idx.symm charts Ω₀ Ω (twistLiftColumns z t) centerValue periods g Y imag P₀ x h c β₀ β
        Wref Wmov (IsScalarTower.toAlgHom ℚ F ℂ) q' (Fintype.card Blk + 15 * ∑ i, Fintype.card (WindowLabels i))
        scale Csample (receivingPlaces F place)) ?_
  intro pv _ πeq hR x hx c _ hc vec tor z₀ base forms keep val grid input
  exact prices.choose_spec.2 (N:=N) scale idx cop place heq P₀ basis β₀ β π φ₀ φ₁ mark pv hR (fun a i => πeq i a)
    compat₀ compat₁ πT κ S hs liftT d₀ b₀ betti pr hμ tr tx tp tk ts Ω₀ Ω (twistLiftColumns z t) centerValue
    charts periods imag g Y hpole hcard markEq x hx c hc input
#print axioms chainRootPricedLayer
end
end Q484.JointCrystal
