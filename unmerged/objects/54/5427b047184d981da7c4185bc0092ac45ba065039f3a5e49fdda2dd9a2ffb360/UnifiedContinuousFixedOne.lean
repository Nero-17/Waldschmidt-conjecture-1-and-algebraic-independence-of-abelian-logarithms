import Q484.SignedDirection.UnifiedFrobFixedBigBoundOne
import Q484.SingleCrystal.ChainSignedStrictFrob
import Q484.SingleCrystal.WindowActualFrobOne
import Q484.CrystalFull.TransportFiniteFunctor
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Division
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits
open Filter Q484.Mixed Q484.Projection.ProjectiveChart
attribute [local instance] WindowTorus.group WindowTorus.comm

variable {K L : Type}
  [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L] 
  [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  [CharZero L] [DecidableEq K] (Wint : WeierstrassCurve.Affine ℤ) [Module.Finite ℤ (Wint.baseChange ℚ).Point]

open scoped TensorProduct
local notation "Idx81" => Fin (Module.finrank ℚ (ℚ ⊗[ℤ] WeierstrassCurve.Affine.Point (WeierstrassCurve.baseChange Wint ℚ)))
variable
  [Algebra K ℂ] [IsScalarTower K L ℂ]
open Q484.HeightFull Q484.Main
attribute [local instance] ActionJinModel.group ActionJinModel.comm
variable (a₂ a₃ : Bool → K)
  [∀ i, (markedShort (a₂ i) (a₃ i)).IsElliptic]
  [∀ i, (((markedShort (a₂ i) (a₃ i)).baseChange K).baseChange ℂ).IsElliptic]
  {jin : ∀ i, ActionJinModel (markedShort (a₂ i) (a₃ i)).a₄ (markedShort (a₂ i) (a₃ i)).a₆}
  (S₀ : Entry75JinSelection (a₂ false) (a₃ false) L (jin false))
  (S₁ : Entry75JinSelection (a₂ true) (a₃ true) L (jin true))
local notation "Wm" => markedShort (a₂ true) (a₃ true)
local notation "W₀" => markedShort (a₂ false) (a₃ false)
set_option quotPrecheck false
local notation "reference" => (show CurvePresentation W₀ L from
    ⟨S₀.M.A,S₀.b,S₀.u,S₀.d.exp,S₀.d.Λ,S₀.d.hexp,S₀.d.hinj,S₀.d.exactness⟩)
local notation "moving" => (show CurvePresentation Wm L from
    ⟨S₁.M.A,S₁.b,S₁.u,S₁.d.exp,S₁.d.Λ,S₁.d.hexp,S₁.d.hinj,S₁.d.exactness⟩)
variable

  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
  [LocallyOfFiniteType G.hom]

local notation "d₀" => (reference).betti
local notation "d₁" => (moving).betti
local notation "B" => (moving).A.variety
local notation "B₀" => (reference).A.variety
local notation "b₀" => (reference).b
local notation "b₁" => (moving).b

local notation "El" => Point (WeierstrassCurve.baseChange Wm L)
local notation "BaseCoord" => (moving).betti.basis
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))




open Q484.SingleCrystal Q484.Smooth Q484.Tensor Q484.Compression Q484.MovingCompare Q484.General Q484.Scales
set_option maxHeartbeats 1800000
local instance strictFrobLocalRigidGuardOnePositive : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
local instance strictFrobLocalDirectionGuardOnePrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
open Q484.Criterion NumberField
open scoped TensorProduct
open Q484.Signed Module
local notation "Pts" => BernardiRationalPoints
open Q484.HeightFull
attribute [local instance] ActionMilneModel.hinc colFintype
open scoped Classical

open Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Arch Q484.Local Q484.HeightFull Q484.AddChange
open scoped NumberField Classical Matrix
attribute [local instance] modeLabelsFintype
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency true
open Q484.FourierCut
universe uD uΓ uR uSha uTarget
open Q484.CrystalFull IsLocalRing
def windowDirectionContinuousFixedOne (n : ℤ) (mult : ℕ)
    (eK : (Wint.baseChange K).Point ≃+ (Wm).Point)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))

    {S : PairIndex Idx81 → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : Idx81 => B)) (vScheme : G ⟶ (∏ᶜ S))
    (sq : IsPullback u vScheme (fibreBaseArrow Idx81 B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : Idx81 => B) k)]
    [∀ j, IsMonHom (vScheme ≫ Pi.π S j)]
    (pole : PairIndex Idx81 → schemePoints B (Over.mk (fieldSpecMap K ℂ)))
    (model : ∀ j, ActionMilneModel (f j) S₁.M.e (pole j))
    {T₀ : Type} [NontriviallyNormedField T₀] [CharZero T₀] [IsUltrametricDist T₀] [CompleteSpace T₀]
    (prime : ℕ) [Fact prime.Prime] [NormedAlgebra ℚ_[prime] T₀] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    {Aπ : Type*} [AddCommGroup Aπ] (Dchart : WindowTowerChart Aπ Idx81)
    (βbase : Idx81 → Fin 2 → ℂ) (γ₀ : PairIndex Idx81 → ℂ)
    [AddGroup.FG (Wint.map (Int.castRingHom ℚ)).Point] (hW : Wint.Δ ≠ 0)
    (addition : rankAdditionSource) (localLog : rankLongSource)
    (lattice : ∀ g₂ g₃ : ℂ, g₂^3 - 27*g₃^2 ≠ 0 → ∃ L : PeriodPair, L.g₂ = g₂ ∧ L.g₃ = g₃)
    (sigma : rankSigmaSource)
    (logUnit : T₀ˣ →* Multiplicative T₀) (hg : NormalizedLog prime (RingHom.id T₀) logUnit)
    (t : Idx81 → T₀) : Prop :=
    ∀ [Algebra.IsAlgebraic ℚ L] [Algebra L T₀] [IsScalarTower ℚ L T₀] [IsAlgClosed T₀]

    [(Wint.baseChange (traceTransportBall T₀)).IsElliptic]
    (O : ValuationSubring L)
    [CharP (ResidueField O) prime]
    [Algebra (ZMod prime) (ResidueField O)] [IsAlgClosed (ResidueField O)]
    (α : O →+* traceTransportBall T₀) [IsLocalHom α]
    (hα : (traceTransportBall T₀).subtype.comp α = (algebraMap L T₀).comp (algebraMap O L))
    (deuring : ∀ (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic]
      (a : AddMonoid.End Y.toAffine.Point), TraceRationalMap a → a ≠ 0 →
        entry75DeuringScheme L prime Y a)

    [((Wint.baseChange (ZMod prime)).baseChange (ResidueField O)).IsElliptic]
    [CharP ((Wint.baseChange (ZMod prime)).baseChange (ResidueField O)).toAffine.FunctionField prime]
    (hpOdd : 2 < prime)
    (comparison : ∀ (E : WeierstrassCurve L) [E.IsElliptic] (a : AddMonoid.End E.toAffine.Point)
        (U : Bool × Bool → MvPolynomial Bool L), represents E U a →
        (∀ n : ℤ, ∃ x, a x ≠ n • x) →
        ∀ [DecidableEq E.toAffine.FunctionField] (chart : TraceAtlas E.toAffine)
          (pull : E.toAffine.FunctionField →ₐ[L] E.toAffine.FunctionField)
          (G : Module.End L (transportH1 E)), tracePullEval chart a pull →
          transportCohomRealizes E E pull G →
       ∃ (H : Type) (_ : AddCommGroup H) (_ : Module ℚ H) (_ : Basis (Fin 2) ℚ H)
         (u : Module.End ℚ H) (cmp : (ℂ ⊗[L] transportH1 E) ≃ₗ[ℂ] (H →ₗ[ℚ] ℂ)),
          ∀ z, cmp (G.baseChange ℂ z) = (cmp z).comp u),

    let Y := (Wint.baseChange (ZMod prime)).baseChange (ResidueField O)
    let β := pointFrob prime 1 (Wint.baseChange (ZMod prime)) (residuePower_fixed_of_card (K:=ResidueField O) prime 1 (by rw [ZMod.card,pow_one]))
    ∀
      (atlas : TraceAtlas Y.toAffine)
      (dual : ↥(traceEndRing Y.toAffine) →+ ↥(traceEndRing Y.toAffine)),
      Entry75DualLaw Y atlas dual →
    ∃ (w : Y.toAffine.FunctionField →ₐ[ResidueField O] Y.toAffine.FunctionField),
    tracePullEval atlas (1 - β) w ∧
    ∃ Rf Bcr : Matrix (Fin 2) (Fin 2) T₀,
      TransportIntegralAction O (algebraMap L T₀) α Y β (Wint.baseChange (traceTransportBall T₀)) Rf ∧
      Bcr.det = 1 ∧
      let a := ((prime:ℤ)+1-entry75PullDegree Y w)
      ∀ {N : Type} [AddCommGroup N] [Module T₀ N] (s : Basis (Fin 2) T₀ N),
    ∀ (good : ∀ i, ∃ (A' : AbelianVariety K) (j : (jin i).X ≅ A'.variety), IsMonHom j.hom ∧ milneGoodModel A')
    (sign : ℤ) (hu : IsUnit sign)
    (hetA : milneNormalization L (moving).A) (hetB : milneNormalization L (reference).A)
    (weilA : WindowWeil Wm L) (weilB : WindowWeil W₀ L)
    (formula : ∀ (l : Nat.Primes) (x y : killedBy l.val El)
      (u v : ℤ × ℤ), complexPointEmbedding Wm L x.val = (moving).betti.exp ((moving).betti.Λ u / l.val) →
      complexPointEmbedding Wm L y.val = (moving).betti.exp ((moving).betti.Λ v / l.val) →
      algebraMap L ℂ (((weilA.e l.val l.property.ne_zero x y).val.toMul) : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((sign * (u.1*v.2-u.2*v.1) : ℤ) : ℂ) / l.val))
    (D : ∀ l : Nat.Primes, ∀ j : PairIndex Idx81, WindowRigidSection l.val (weierstrassBasePoint Wm L ((fun i => eK (windowDirectionPoints (K:=K) Wint mult i)) j.val.2))
      ⟨(moving).tower (fun i => eK (windowDirectionPoints (K:=K) Wint mult i)) l 0 j.val.2, (moving).start (fun i => eK (windowDirectionPoints (K:=K) Wint mult i)) l j.val.2⟩
      (weierstrassKernel_base Wm L l.val ((fun i => eK (windowDirectionPoints (K:=K) Wint mult i)) j.val.2)) (curveTorusInjection L (curve_torus_multiplication K (WindowTorus.comult K)) (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc)) ((moving).b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))) ((entry75JinInverse weilA).e l.val l.property.ne_zero))

    (image : ((moving).betti.tate.range.FiniteIndex ∧
      ∃ A : ∀ p : Nat.Primes, Mat2 ℚ_[p.val],
        (∀ (p : Nat.Primes) (t : ℚ_[p.val]), A p ≠ t • (1 : Mat2 ℚ_[p.val])) ∧
        ∀ p g, A p * (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix ((reference).betti.tate g p).val =
          (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix ((reference).betti.tate g p).val * A p) ∨
      ((moving).betti.sameDetTate d₀ ((moving).betti.weilDetOfPerfect d₀ ((entry75JinInverse weilA).pairings weilB (moving).betti (reference).betti))).range.FiniteIndex)
    (bertrand : ∃ H : AddSubgroup (Idx81 → El),
      (∃ m : ℕ, 0 < m ∧ m • (fun i => weierstrassBasePoint Wm L ((fun i => eK (windowDirectionPoints (K:=K) Wint mult i)) i)) ∈ H) ∧
      (H ≠ ⊤ → ∃ c : Idx81 → ℤ, c ≠ 0 ∧ ∀ x ∈ H, ∑ i, c i • x i = 0) ∧
      (letI : TopologicalSpace El := ⊥
                ∃ V : Set (adelicTate Idx81 El), IsOpen V ∧
                  ((adelicKummerMap Wm L (fun i => eK (windowDirectionPoints (K:=K) Wint mult i)) ((moving).tower (fun i => eK (windowDirectionPoints (K:=K) Wint mult i))) ((moving).start (fun i => eK (windowDirectionPoints (K:=K) Wint mult i))) ((moving).step (fun i => eK (windowDirectionPoints (K:=K) Wint mult i)))).range : Set (adelicTate Idx81 El)) =
                    V ∩ {x | ∀ l n, x.val l n ∈ H}))
    [IsAlgClosure K L]
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)


    (data :
      ∀ (p : MvPolynomial (MarkIndex Idx81 (PairIndex Idx81) ⊕ (Fin 2 × Fin 2)) ℚ)
        (anchor : MarkIndex Idx81 (PairIndex Idx81) ⊕ Fin 5 → ℕ), anchorValue p anchor ≠ 0 →
        let k := 2 * degreeBound p
        let d := (Fintype.card (Col Idx81 (PairIndex Idx81)))^k
        let w := tensorPower k (rawFrame Dchart.Ω₀.adjugate (manyNodeSplitB Dchart.Ω₀ Dchart.Ω₁) (manyNodeFrameMark βbase γ₀))
        let word : FrameWord Idx81 (PairIndex Idx81) k := fun _ => .scalar
        let initial := symmetryForms (Col Idx81 (PairIndex Idx81)) k
        let b := 100*d*k
        2 ≤ k → 0 < b →
        let l := prime
          ∀ (j q : ℕ → ℕ) (pool : ℕ → Finset ℕ),
            Tendsto (fun r => Q484.Main.stageSize d (level b d r) (j r)) atTop atTop →
            Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop →
            (∀ᶠ r in atTop, DenseSelectedAt word w initial k l b d r (j r) (q r) (pool r)) →
            (∀ᶠ r in atTop, pool r = Q484.Main.primeWindowSet (window b r (j r))) →
            Tendsto (fun r => window b r (j r)) atTop atTop →
            (∀ᶠ r in atTop, ∀ l ∈ pool r, window b r (j r) ≤ l) →
            let F := fun r => stageSystem w initial d (level b d) (cutoff b) r (j r)
            let m := fun r => Q484.Main.sampledIndex (F r) (pool r) (q r)
            let N := fun r => (m r)^k
            PaperScale m (fun r => degree b r (j r)) →
            (∀ᶠ r in atTop, degree b r (j r) ≤ (∏ t ∈ pool r, t) ∧
              Q484.Main.stageSize d (level b d r) (j r) ≤ m r ∧
              m r ≤ 2 * Q484.Main.stageSize d (level b d r) (j r) ∧ ¬ l ∣ m r) →
            ∀ [∀ r, ∀ t : ↥(pool r), Fact t.val.Prime] [∀ r, NeZero (N r)],
            ∀ (hdv : ∀ r, ∀ t : ↥(pool r), t.val ∣ N r),
            ∀ (M : ℕ → IntermediateField K L)
              [∀ t, NumberField (M t)] [∀ t, IsGalois K (M t)] [∀ t, FiniteDimensional K (M t)]
              [∀ t, IsScalarTower ℚ K (M t)] (e : ℕ)
              (hd : ∀ t, Module.finrank K (M t) ≤ N t ^ e)
              (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
              (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R)
              (ker : ∀ t, (M t).fixingSubgroup = divStabilizer K L (N t) (towerPoints K (M t) L G (Q t)) ⊓
                divStabilizer K L (N t) (0 : fieldRows S₀.M.A.variety L) ⊓
                divStabilizer K L (N t) (0 : fieldRows S₁.M.A.variety L))
              (ontoG : ∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L G)))
              (ontoB : ∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L B₀)))
              (ontoC : ∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L B))),
              ∃ (D : ℕ) (cost : ℝ) (α β C D₀ r₀ : ℝ) (en nv cap : ℕ),
              0 < β ∧ 0 ≤ C ∧ β+C+3 < D₀ ∧ 0 < D ∧ 0 < α ∧ α < 1/(b:ℝ) ∧ 0 ≤ r₀ ∧ 11 ≤ cap ∧ r₀+1 < β ∧
              (∀ᶠ r in atTop, prevBits b r (j r) ≤ (m r)^3 →
              ∀ v ∈ equationSpace ℂ (F r), ‖w - v‖ ≤ ((2:ℝ)^((m r / 2)^5))⁻¹ →
              ∀ h : ∀ i, anchor i < (m r)^D,
              ∃ (c : Node Idx81 (PairIndex Idx81) ((m r)^D) → Cross Idx81 (PairIndex Idx81) ℂ) (c₀ z : Cross Idx81 (PairIndex Idx81) T₀),
                let y : Node Idx81 (PairIndex Idx81) ((m r)^D) := fun i => ⟨anchor i,h i⟩
                let sub := equationSpace ℂ (F r)
                let form := frameForm (Q484.JointCrystal.coeff p)
                let jet := physicalJet k Dchart.Ω₀.adjugate c (gridValue p) y
                sub ⊓ LinearMap.ker form.toLinearMap < sub →
                ∀ vv : Node Idx81 (PairIndex Idx81) ((m r)^D) → FrameTensor Idx81 (PairIndex Idx81) k,
                (∀ i, vv i ∈ sub) → (∀ i, form (vv i) = 0) →
                (∀ i, ‖jet i - vv i‖ ≤ ((2:ℝ)^((m r)^4))⁻¹) →
                entry75GuardEstimatesBigBound prime place k en nv cap β C D₀ cost α r₀ (m r) (degree b r (j r)) ↥(M r)
                  (receivingJet p (windowDirectionMarks Wint (standardWindowBernardi Wint ⟨prime,Fact.out⟩ hW addition localLog lattice sigma T₀ logUnit hg) n mult t) Bcr c₀ z y =
                    Q484.Readout.pureCoordinates k (jetDirection Idx81 (PairIndex Idx81) T₀))))
    (dual : Type uD) [AddCommGroup dual] [Module (PowerSeries ℤ_[prime]) dual]
    (col : Fin 2 → dual →ₗ[PowerSeries ℤ_[prime]] PowerSeries ℤ_[prime])
    {Γ₁ : Type uΓ} {coeffs : Type uR} {target : Type*}
    [Group Γ₁] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁]
    [AddCommGroup coeffs] [TopologicalSpace coeffs] [IsTopologicalAddGroup coeffs]
    [DistribMulAction Γ₁ coeffs] [ContinuousSMul Γ₁ coeffs] [AddCommGroup target]
    (H : Subgroup Γ₁) [H.Normal] (A : AddSubgroup (H → coeffs))
    (locInf : (H → coeffs) → target)
    (hloc : ∀ a b, a ∈ signedCocycles H coeffs → b ∈ signedCocycles H coeffs →
      locInf (a + b) = locInf a + locInf b)
    (tate : dual →+ target →+ AddCircle (1 : ℚ))
    (hz : ∀ m, locInf (signedCoboundary H coeffs m) = 0)
    (gammaAction : Γ₁) (c : (PowerSeries ℤ_[prime])ˣ)
    (cov : ∀ b : H → coeffs, b ∈ signedCocycles H coeffs →
      ∀ j : dual, tate j (locInf (fun n : H => gammaAction • b (signedConj H gammaAction n))) =
        tate (c.val • j) (locInf b)),
    let away := cyclotomicAway H A
    let signed := fun i => selmerSignedGroup away locInf tate (col i) hloc
    ∀ (σ : ∀ i, ↥(signed i) ≃+ ↥(signed i))
    [∀ i, Module (PowerSeries ℤ_[prime]) (KummerChar (signed i))]
    (ξ : Fin 2 → PowerSeries ℤ_[prime]) (Sha : Type uSha) [Nonempty Sha]
    (hp : 2 < prime) (ha : (prime : ℤ) ∣ a)
    (perfect : Function.Surjective tate) (hr : 0 < (Module.finrank ℤ (Wint.baseChange ℚ).Point))
    (hc : c.val * (PowerSeries.X + 1) = 1)
    (contT : continuousTateAction prime tate)
    (hb : ∀ i, continuousDualAction prime (signed i) (cyclotomicConj H coeffs gammaAction))
    (source : signedRowContinuousDirection H A locInf tate col hloc gammaAction c (Wint.baseChange ℚ) a hp ha hz σ ξ Sha),
    ∃ _ : Module (PowerSeries ℤ_[prime]) (KummerChar (selmerStrictGroup away locInf hloc)),
    let chosen := standardWindowBernardi Wint ⟨prime,Fact.out⟩ hW addition localLog lattice sigma T₀ logUnit hg
    signedRowDirectionAt (Wint.baseChange ℚ) prime a dual col away locInf hloc tate hz σ ξ Sha hp ha perfect hr (F₀:=L) s (windowTransportEnd s Rf.transpose)
      (algebraMap ℚ_[prime] T₀) chosen.Q chosen.T chosen.hs


theorem windowDirectionContinuousFixedOne_of_prev (n : ℤ) (mult : ℕ)
    (eK : (Wint.baseChange K).Point ≃+ (Wm).Point)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))

    {S : PairIndex Idx81 → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : Idx81 => B)) (vScheme : G ⟶ (∏ᶜ S))
    (sq : IsPullback u vScheme (fibreBaseArrow Idx81 B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : Idx81 => B) k)]
    [∀ j, IsMonHom (vScheme ≫ Pi.π S j)]
    (pole : PairIndex Idx81 → schemePoints B (Over.mk (fieldSpecMap K ℂ)))
    (model : ∀ j, ActionMilneModel (f j) S₁.M.e (pole j))
    {T₀ : Type} [NontriviallyNormedField T₀] [CharZero T₀] [IsUltrametricDist T₀] [CompleteSpace T₀]
    (prime : ℕ) [Fact prime.Prime] [NormedAlgebra ℚ_[prime] T₀] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    {Aπ : Type*} [AddCommGroup Aπ] (Dchart : WindowTowerChart Aπ Idx81)
    (βbase : Idx81 → Fin 2 → ℂ) (γ₀ : PairIndex Idx81 → ℂ)
    [AddGroup.FG (Wint.map (Int.castRingHom ℚ)).Point] (hW : Wint.Δ ≠ 0)
    (addition : rankAdditionSource) (localLog : rankLongSource)
    (lattice : ∀ g₂ g₃ : ℂ, g₂^3 - 27*g₃^2 ≠ 0 → ∃ L : PeriodPair, L.g₂ = g₂ ∧ L.g₃ = g₃)
    (sigma : rankSigmaSource)
    (logUnit : T₀ˣ →* Multiplicative T₀) (hg : NormalizedLog prime (RingHom.id T₀) logUnit)
    (t : Idx81 → T₀)
    (prev : windowDirectionFrobFixedBigBoundOne.{uD,uΓ,uR,uSha,_,uTarget} Wint a₂ a₃ (jin:=jin) S₀ S₁ G n mult eK R f u vScheme sq pole model
      (T₀:=T₀) prime place Dchart βbase γ₀ hW addition localLog lattice sigma logUnit hg t) :
    windowDirectionContinuousFixedOne.{uD,uΓ,uR,uSha,_,uTarget} Wint a₂ a₃ (jin:=jin) S₀ S₁ G n mult eK R f u vScheme sq pole model
      (T₀:=T₀) prime place Dchart βbase γ₀ hW addition localLog lattice sigma logUnit hg t := by
  intro _ _ _ _ _ O _ _ _ α _ hα deuring _ _ hpOdd comparison
  letI := transportFiniteComplete (K:=T₀) prime
  intro Y β atlas dual norm
  obtain ⟨w,hw,Rf,Bcr,act,det,run⟩ :=
    prev O α hα deuring (⊥ : IntermediateField ℚ L) hpOdd comparison atlas dual norm
  refine ⟨w,hw,Rf,Bcr,act,det,?_⟩
  intro a N _ _ s good sign hu hetA hetB weilA weilB formula D image bertrand alg ball Γ planes data
  intro J _ _ col Γ₁ M target _ _ _ _ _ _ _ _ _ H _ A locInf hloc tate hz gammaAction c cov
  intro away signed σ _ ξ Sha _ hp ha perfect hr hc contT hb source
  obtain ⟨inst,fr⟩ := source.existsFrob cov hr perfect hc contT hb
  letI := inst
  exact ⟨inst,run s good sign hu hetA hetB weilA weilB formula D image bertrand ball planes data
    J col away locInf hloc tate hz σ ξ Sha hp ha perfect hr fr⟩
#print axioms windowDirectionContinuousFixedOne_of_prev
end Q484.JointCrystal
