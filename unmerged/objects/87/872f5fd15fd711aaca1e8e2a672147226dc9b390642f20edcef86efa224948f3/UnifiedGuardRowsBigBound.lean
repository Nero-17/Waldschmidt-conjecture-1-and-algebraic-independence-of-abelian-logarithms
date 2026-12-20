import Q484.SignedDirection.Entry75GuardTowerBigBound
import Q484.SignedDirection.UnifiedMarked
import Q484.JointCrystal.Entry75GuardWindow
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
  [CharZero L] [DecidableEq K] (Wint : WeierstrassCurve.Affine ℤ) [Module.Finite ℤ (Wint.baseChange ℚ).Point] (W₀ : WeierstrassCurve.Affine K) {Wm : WeierstrassCurve.Affine K} [Wm.IsElliptic]

open scoped TensorProduct
local notation "Idx81" => Fin (Module.finrank ℚ (ℚ ⊗[ℤ] WeierstrassCurve.Affine.Point (WeierstrassCurve.baseChange Wint ℚ)))
variable
  [Algebra K ℂ] [IsScalarTower K L ℂ]
  (reference : CurvePresentation W₀ L) (moving : CurvePresentation Wm L)

  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
  [LocallyOfFiniteType G.hom]

local notation "d₀" => reference.betti
local notation "d₁" => moving.betti
local notation "B" => moving.A.variety
local notation "B₀" => reference.A.variety
local notation "b₀" => reference.b
local notation "b₁" => moving.b

local notation "El" => Point (WeierstrassCurve.baseChange Wm L)
local notation "BaseCoord" => moving.betti.basis
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))




open Q484.SingleCrystal Q484.Smooth Q484.Tensor Q484.Compression Q484.MovingCompare Q484.General Q484.Scales
set_option maxHeartbeats 1800000
local instance guardMarkedPositiveBigBound : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
local instance curveGuard81PrimeFactBigBound (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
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
theorem unifiedGuardRowsBigBound (n : ℤ) (mult : ℕ)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))

    {S : PairIndex Idx81 → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : Idx81 => B)) (vScheme : G ⟶ (∏ᶜ S))
    (sq : IsPullback u vScheme (fibreBaseArrow Idx81 B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : Idx81 => B) k)]
    [∀ j, IsMonHom (vScheme ≫ Pi.π S j)]
    (emb : moving.A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion emb]
    (hemb : emb ≫ projection (Fin 3) K = moving.A.variety.hom)
    (pole : PairIndex Idx81 → schemePoints B (Over.mk (fieldSpecMap K ℂ)))
    (model : ∀ j, ActionMilneModel (f j) emb (pole j))
    (hgA : milneGoodModel moving.A) (hgB : milneGoodModel reference.A)
    (hetA : milneNormalization L moving.A) (hetB : milneNormalization L reference.A)
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)

    {T₀ : Type} [NontriviallyNormedField T₀] [CharZero T₀] [IsUltrametricDist T₀] [CompleteSpace T₀]
    (prime : ℕ) [Fact prime.Prime] [NormedAlgebra ℚ_[prime] T₀] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (Bcr : Matrix (Fin 2) (Fin 2) T₀)
    {Aπ : Type*} [AddCommGroup Aπ] (Dchart : WindowTowerChart Aπ Idx81)
    (βbase : Idx81 → Fin 2 → ℂ) (γ₀ : PairIndex Idx81 → ℂ)
    (t : Idx81 → T₀)
    [AddGroup.FG (Wint.map (Int.castRingHom ℚ)).Point] (hW : Wint.Δ ≠ 0)
    (addition : rankAdditionSource) (localLog : rankLongSource)
    (lattice : ∀ g₂ g₃ : ℂ, g₂^3 - 27*g₃^2 ≠ 0 → ∃ L : PeriodPair, L.g₂ = g₂ ∧ L.g₃ = g₃)
    (sigma : rankSigmaSource)
    (logUnit : T₀ˣ →* Multiplicative T₀) (hg : NormalizedLog prime (RingHom.id T₀) logUnit)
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
            ∀ goal : Prop, (∀ (M : ℕ → IntermediateField K L)
              [∀ t, NumberField (M t)] [∀ t, IsGalois K (M t)] [∀ t, FiniteDimensional K (M t)]
              [∀ t, IsScalarTower ℚ K (M t)] (e : ℕ)
              (hd : ∀ t, Module.finrank K (M t) ≤ N t ^ e)
              (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
              (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R)
              (ker : ∀ t, (M t).fixingSubgroup = divStabilizer K L (N t) (towerPoints K (M t) L G (Q t)) ⊓
                divStabilizer K L (N t) (0 : fieldRows reference.A.variety L) ⊓
                divStabilizer K L (N t) (0 : fieldRows moving.A.variety L))
              (D : ℕ) (cost : ℝ) (α β C D₀ r₀ : ℝ) (en nv cap : ℕ),
              0 < β → 0 ≤ C → β+C+3 < D₀ → 0 < D → 0 < α → α < 1/(b:ℝ) → 0 ≤ r₀ → 11 ≤ cap → r₀+1 < β →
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
                    Q484.Readout.pureCoordinates k (jetDirection Idx81 (PairIndex Idx81) T₀))) → goal) → goal) :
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
            ∃ (D : ℕ) (cost : ℝ) (α β C D₀ : ℝ) (ef ep en nv cap : ℕ),
              0 < β ∧ 0 ≤ C ∧ β+C+3 < D₀ ∧ 0 < D ∧ 0 < α ∧ α < 1/(b:ℝ) ∧ ∀ᶠ r in atTop,
              prevBits b r (j r) ≤ (m r)^3 →
              ∀ v ∈ equationSpace ℂ (F r), ‖w - v‖ ≤ ((2:ℝ)^((m r / 2)^5))⁻¹ →
              ∀ h : ∀ i, anchor i < (m r)^D,
              ∃ (c : Node Idx81 (PairIndex Idx81) ((m r)^D) → Cross Idx81 (PairIndex Idx81) ℂ) (c₀ z : Cross Idx81 (PairIndex Idx81) T₀),
                WindowDyadicRows prime place k ef ep en nv cap β C D₀ cost
                  (upperQ α (m r) (degree b r (j r)))
              p (windowDirectionMarks Wint (standardWindowBernardi Wint ⟨prime,Fact.out⟩ hW addition localLog lattice sigma T₀ logUnit hg) n mult t) Bcr Dchart.Ω₀.adjugate (F r) (m r) (fun i => ⟨anchor i,h i⟩) c c₀ z := by
  letI : ∀ j, Mono (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (windowMilneKernel (model j)).1
  letI : ∀ j, IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (model j).hinc
  intro p anchor nz k d' w word initial b' hk hb l jr q pool hsize hdegree hsel heq hlim hlo F m N'
  intro hscale hbound _ _ hdv
  refine data p anchor nz hk hb jr q pool hsize hdegree hsel heq hlim hlo hscale hbound hdv _ ?_
  intro M _ _ _ _ e hd Q hQ ker D' cost α' β C D₀ r₀ en nv cap hβ hC hD hd' hα hα' hr₀ hcap hexpo rows
  refine ⟨D',cost,α',β,C,D₀,k*(e+1)+1,k*(e+1)+1,en,nv,cap,hβ,hC,hD,hd',hα,hα',?_⟩
  have estimates := entry75GuardTowerBigBound G R moving.A reference.A f u vScheme sq (WindowTorus.waveComult K)
    (fun j => (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc))
    (fun j => (windowMilneKernel (model j)).2.1) (fun j => (windowMilneKernel (model j)).2.2)
    emb hemb (fun j => windowMilneSections (model j)) hgA hgB hetA hetB M N' m k e
    (fun _ => le_rfl) hd Q hQ ker prime place en nv cap β C D₀ cost α' r₀ hα hr₀ hscale hk hcap hexpo ball
  filter_upwards [rows,estimates] with r row step
  intro bits vv vin close h
  obtain ⟨c,c₀,z,hc⟩ := row bits vv vin close h
  exact ⟨c,c₀,z,step p (windowDirectionMarks Wint (standardWindowBernardi Wint ⟨prime,Fact.out⟩ hW addition localLog lattice sigma T₀ logUnit hg) n mult t) Bcr Dchart.Ω₀.adjugate (F r)
    (fun i => ⟨anchor i,h i⟩) c c₀ z hc⟩
#print axioms unifiedGuardRowsBigBound
end Q484.JointCrystal
