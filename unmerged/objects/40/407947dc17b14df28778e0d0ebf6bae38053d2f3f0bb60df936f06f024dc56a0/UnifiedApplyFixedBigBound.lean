import Q484.SignedDirection.UnifiedGuardTower
import Q484.SignedDirection.UnifiedApplyBigBound
import Q484.SignedDirection.UnifiedRigidGuardBigBound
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
local instance fixedBigBoundLocalRigidGuardPositive : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
local instance fixedBigBoundLocalDirectionGuardPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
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
universe uD uΓ uR uSha
def windowDirectionConclusionFixedBigBound (n : ℤ) (mult : ℕ)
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
    : Prop :=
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

    (Bcr : Matrix (Fin 2) (Fin 2) T₀)
    {F₀ : Type} [Field F₀] [CharZero F₀] [Algebra F₀ T₀] [Algebra.IsAlgebraic ℚ F₀] [IsScalarTower ℚ F₀ T₀]
    {N : Type} [AddCommGroup N] [Module T₀ N]
    {s : Basis (Fin 2) T₀ N} {v : N →ₗ[T₀] N}
    (A : Matrix (Fin 2) (Fin 2) F₀) (a : ℤ)
    (det : Bcr.det = 1)
    (inter : A.map (algebraMap F₀ T₀) * Bcr = Bcr * (LinearMap.toMatrix s s v).transpose)
    (ht : A.trace = (a : F₀)) (hd : A.det = (prime : F₀))
    (t : Idx81 → T₀)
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
    {Γ₁ : Type uΓ} {coeffs : Type uR} {target : Type*} [Group Γ₁] [TopologicalSpace Γ₁] [AddCommGroup coeffs]
    [DistribMulAction Γ₁ coeffs] [TopologicalSpace coeffs] [IsTopologicalAddGroup coeffs]
    [AddCommGroup target] (away : AddSubgroup (Γ₁ → coeffs)) (locInf : (Γ₁ → coeffs) → target)
    (hloc : ∀ a b, a ∈ signedCocycles Γ₁ coeffs → b ∈ signedCocycles Γ₁ coeffs →
      locInf (a + b) = locInf a + locInf b)
    (tate : dual →+ target →+ AddCircle (1 : ℚ))
    (hz : ∀ m, locInf (signedCoboundary Γ₁ coeffs m) = 0)
    (σ : ∀ i, ↥(selmerSignedGroup away locInf tate (col i) hloc) ≃+
      ↥(selmerSignedGroup away locInf tate (col i) hloc))
    [∀ i, Module (PowerSeries ℤ_[prime]) (KummerChar (selmerSignedGroup away locInf tate (col i) hloc))]
    (ξ : Fin 2 → PowerSeries ℤ_[prime]) (Sha : Type uSha) [Nonempty Sha]
    (hp : 2 < prime) (ha : (prime : ℤ) ∣ a)
    [Module (PowerSeries ℤ_[prime]) (KummerChar (selmerStrictGroup away locInf hloc))]
    (perfect : Function.Surjective tate) (hr : 0 < (Module.finrank ℤ (Wint.baseChange ℚ).Point)) 
    [IsAlgClosed T₀]
    (run : signedRowDirectionFrob (Wint.baseChange ℚ) prime a dual col away locInf hloc tate hz σ ξ Sha hp ha perfect hr),
    let chosen := standardWindowBernardi Wint ⟨prime,Fact.out⟩ hW addition localLog lattice sigma T₀ logUnit hg
    signedRowDirectionAt (Wint.baseChange ℚ) prime a dual col away locInf hloc tate hz σ ξ Sha hp ha perfect hr (F₀:=F₀) s v
      (algebraMap ℚ_[prime] T₀) chosen.Q chosen.T chosen.hs

theorem windowDirectionApplyFixedBigBound (n : ℤ) (mult : ℕ)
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
    (proj : ((fun k => b₁ (mapFieldPoints (u ≫ Pi.π (fun _ : Idx81 => B) k)
      (restrictPoints G (fieldPointArrow K L) R)))) =
      fun j => weierstrassBasePoint Wm L ((fun i => eK (windowDirectionPoints (K:=K) Wint mult i)) j))
    (g₂ : Idx81 ⊕ (Bool × Fin 2) → K) (Y : ∀ i, (Labels (upperMarks (I := Idx81))) i → K) (imag : K)
    (Csample : ℝ) (hsample : 0 ≤ Csample) (poleCount recvCount awayCount : ℕ)
    (hdiv : (standardWindowBernardi Wint ⟨prime,Fact.out⟩ hW addition localLog lattice sigma T₀ logUnit hg).bound ∣ mult)
    (ground : entry75GroundData Wm W₀ reference moving G R f u vScheme sq S₁.M.e S₁.M.he pole model place Dchart βbase γ₀ g₂ Y imag prime Csample poleCount recvCount awayCount)
    (hn : n ≠ 0) (hmult : 0 < mult) :
    windowDirectionConclusionFixedBigBound Wint a₂ a₃ (jin:=jin) S₀ S₁ G n mult eK R f u vScheme sq pole model
      (T₀:=T₀) prime place Dchart βbase γ₀ hW addition localLog lattice sigma logUnit hg := by
  intro good sign hu hetA hetB weilA weilB formula D image bertrand alg ball Bcr
  intro F₀ _ _ _ _ _ N _ _ s v A a det inter ht hd t Γ planes data
  have run := windowDirectionApplyBigBound Wint a₂ a₃ (jin:=jin) S₀ S₁ G n mult eK R f u vScheme sq
    pole model (T₀:=T₀) prime place Dchart βbase γ₀ hW addition localLog lattice sigma logUnit hg
    proj g₂ Y imag Csample hsample poleCount recvCount awayCount hdiv ground hn hmult
  refine run good sign hu hetA hetB weilA weilB formula D image bertrand ball Bcr
    (F₀:=F₀) (s:=s) (v:=v) A a det inter ht hd t planes ?_
  intro p anchor nz k d' w word initial b' hk hb l jr q pool hsize hdegree hsel heq hlim hlo F m N'
  intro hscale hbound _ _ hdv goal give
  obtain ⟨M,hM,hnorm,hD,Q,hQ,ontoG,ontoB,ontoC,ker⟩ :=
    unifiedGuardTower Wint W₀ reference moving G R f u vScheme sq S₁.M.e S₁.M.he pole model N'
  letI : ∀ t, Normal K (M t) := hnorm
  letI : ∀ t, FiniteDimensional K (M t) := hM
  letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
  letI : ∀ t, IsScalarTower ℚ K (M t) := fun t => by infer_instance
  letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
  obtain ⟨D',cost,α',β,C,D₀,r₀,en,nv,cap,hβ,hC,hD',hd',hα,hα',hr₀,hcap,hexpo,rows⟩ :=
    data p anchor nz hk hb jr q pool hsize hdegree hsel heq hlim hlo hscale hbound hdv
      M _ hD Q hQ ker ontoG ontoB ontoC
  exact give M _ hD Q hQ ker D' cost α' β C D₀ r₀ en nv cap hβ hC hD' hd' hα hα' hr₀ hcap hexpo rows
#print axioms windowDirectionApplyFixedBigBound
end Q484.JointCrystal
