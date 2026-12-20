import Q484.JointCrystal.Entry75LocalWindow
import Q484.JointCrystal.Entry75SchemeRational
import Q484.JointCrystal.Entry75StandardWindow
import Q484.JointCrystal.Entry75RationalMultiplier
import Q484.JointCrystal.Entry75LegendreGlobal
import Q484.JointCrystal.Entry75ShortScheme
import Q484.JointCrystal.Entry75MilneWeil
import Q484.JointCrystal.Entry75SchemeCommL
import Q484.JointCrystal.Entry75FromShort
import Q484.JointCrystal.Entry75MilneDyadic
import Q484.JointCrystal.Entry75WeilInputs
import Q484.SingleCrystal.WindowLineSections
import Q484.JointCrystal.Entry75OnReferenceDyadic
import Q484.JointCrystal.Entry75ModelDyadic
import Q484.JointCrystal.Entry75ComplexInputs
import Q484.JointCrystal.Entry75ActualUniformWindow
import Q484.JointCrystal.Entry75BertrandRows
import Q484.SingleCrystal.CurveChosenWave
import Q484.JointCrystal.Entry75ScalarLift
import Q484.JointCrystal.Entry75UniformMultiplier
import Q484.JointCrystal.Entry75EvalComplex
import Q484.JointCrystal.Entry75GermData
import Q484.JointCrystal.Entry75LiftGraph
import Q484.JointCrystal.Entry75ExpDerivative
import Q484.JointCrystal.Entry75PeriodZeta
import Q484.JointCrystal.Entry75HalfLegendre
import Q484.JointCrystal.Entry75Differential
import Q484.JointCrystal.Entry75AnalyticPeriods
import Q484.JointCrystal.Entry75WaveWindow
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.JointCrystal Q484.CrystalFull
open Q484.Height Q484.Division
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits
open Filter Q484.Mixed Q484.Projection.ProjectiveChart

open Q484.SingleCrystal Q484.Smooth Q484.Tensor Q484.Compression Q484.MovingCompare Q484.General Q484.Scales
set_option maxHeartbeats 4800000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
local instance entry75SchemeWindowPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
open Q484.Criterion NumberField
open scoped TensorProduct PeriodPair Topology
attribute [local instance] WindowTorus.group WindowTorus.comm
open Q484.HeightFull
attribute [local instance] ActionMilneModel.hinc
theorem entry75SchemeWindow
    {L : Type} [Field L] [CharZero L] [DecidableEq L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L]
    (liftCurve : WeierstrassCurve L) [liftCurve.IsElliptic] (α : AddMonoid.End liftCurve.toAffine.Point)
    (cohom : Module.End L (transportH1 liftCurve)) (d b : ℕ) (A : Matrix (Fin 2) (Fin 2) L) (prime : ℕ) [Fact prime.Prime]
    {T₀ : Type} [NormedField T₀] [CharZero T₀] [Algebra L T₀] [IsScalarTower ℚ L T₀] [IsAlgClosed T₀]
    (Bp : Matrix (Fin 2) (Fin 2) T₀)
    (det : Bp.det = 1)
    (Φ : Matrix (Fin 2) (Fin 2) T₀) (hΦ : Φ = Bp⁻¹ * A.map (algebraMap L T₀) * Bp)
    (lift : LiftShortAction liftCurve α A)
    (coeffs : ∀ (σ : L →+* ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℚ),
      C.det ≠ 0 → C * (algebraMap ℚ ℂ).mapMatrix X = σ.mapMatrix A * C →
      A.trace = (((d : ℤ) + 1 - b : ℤ) : L) ∧ A.det = (d : L) ∧
      ∀ n : ℤ, (A - (n : Matrix (Fin 2) (Fin 2) L)).det ≠ 0)

    (short : A = traceGauge (-(liftCurve.b₂/12)) * transportCohomMatrix liftCurve liftCurve cohom * traceGauge (liftCurve.b₂/12))
    (hns : ∀ n : ℤ, ∃ x, α x ≠ n • x) :
  ∀ {I K : Type} [LinearOrder I] [Fintype I]
  [Field K] [NumberField K]  [Algebra K L] [IsGalois K L] 
   [Algebra L ℂ] 
   [DecidableEq K] (W W₀ : WeierstrassCurve.Affine K) [W.IsElliptic] (href : W₀.map (algebraMap K L) = liftCurve)
  [Algebra K ℂ] [IsScalarTower K L ℂ]
  (reference : CurvePresentation W₀ L) (moving : CurvePresentation W L)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
  [LocallyOfFiniteType G.hom]

[Finite (PairIndex I)] (n : ℤ) (hn : n ≠ 0)
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (skew : ∀ i j, E i j = -E j i) (unit : IsUnit E.det)
    (P : I → W.Point)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))

    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ moving.A.variety)
    (u : G ⟶ (∏ᶜ fun _ : I => moving.A.variety)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback u v (fibreBaseArrow I moving.A.variety) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => moving.A.variety) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (hb₀ : letI := weierstrassAction W₀ L
           ∀ (g : L ≃ₐ[K] L) y, reference.b (g • y) = g • reference.b y)
    (hb₁ : letI := weierstrassAction W L
           ∀ (g : L ≃ₐ[K] L) y, moving.b (g • y) = g • moving.b y)
    (emb : moving.A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion emb]
    (hemb : emb ≫ projection (Fin 3) K = moving.A.variety.hom)
    (pole : PairIndex I → schemePoints moving.A.variety (Over.mk (fieldSpecMap K ℂ)))
    (model : ∀ j, ActionMilneModel (f j) emb (pole j))
    (hgA : milneGoodModel moving.A) (hgB : milneGoodModel reference.A)
    (hetA : milneNormalization L moving.A) (hetB : milneNormalization L reference.A)
    (proj : ((fun k => moving.b (mapFieldPoints (u ≫ Pi.π (fun _ : I => moving.A.variety) k)
      (restrictPoints G (fieldPointArrow K L) R)))) =
      fun j => weierstrassBasePoint W L (P j))
    (weilA : WindowWeil W L) (weilB : WindowWeil W₀ L)
    (comparison : ∀ l : Nat.Primes, ∀ (x y : killedBy l.val (Point (W.baseChange L))),
      x.val = (periodTower W L moving.betti.exp moving.betti.Λ moving.betti.hexp moving.betti.hinj moving.betti.exactness moving.betti.ha).val l 0 0 →
      y.val = (periodTower W L moving.betti.exp moving.betti.Λ moving.betti.hexp moving.betti.hinj moving.betti.exactness moving.betti.ha).val l 0 1 →
      algebraMap L ℂ (((weilA.e l.val l.property.ne_zero x y).val.toMul) : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((-E 0 1 : ℤ) : ℂ) / l.val))
    (D : ∀ l : Nat.Primes, ∀ j : PairIndex I, WindowRigidSection l.val (weierstrassBasePoint W L (P j.val.2))
      ⟨moving.tower P l 0 j.val.2, moving.start P l j.val.2⟩
      (weierstrassKernel_base W L l.val (P j.val.2)) (curveTorusInjection L (curve_torus_multiplication K (WindowTorus.waveComult K)) (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc)) (moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))) (weilA.e l.val l.property.ne_zero))
    (image : (moving.betti.tate.range.FiniteIndex ∧
      ∃ A : ∀ p : Nat.Primes, Mat2 ℚ_[p.val],
        (∀ (p : Nat.Primes) (t : ℚ_[p.val]), A p ≠ t • (1 : Mat2 ℚ_[p.val])) ∧
        ∀ p g, A p * (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (reference.betti.tate g p).val =
          (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (reference.betti.tate g p).val * A p) ∨
      (moving.betti.sameDetTate reference.betti (moving.betti.weilDetOfPerfect reference.betti (weilA.pairings weilB moving.betti reference.betti))).range.FiniteIndex)
    (indep : LinearIndependent ℤ P)
    (bertrand : ∃ H : AddSubgroup (I → Point (W.baseChange L)),
      (∃ m : ℕ, 0 < m ∧ m • (fun i => weierstrassBasePoint W L (P i)) ∈ H) ∧
      (H ≠ ⊤ → ∃ c : I → ℤ, c ≠ 0 ∧ ∀ x ∈ H, ∑ i, c i • x i = 0) ∧
      (letI : TopologicalSpace (Point (W.baseChange L)) := ⊥
       ∃ V : Set (adelicTate I (Point (W.baseChange L))), IsOpen V ∧
         ((adelicKummerMap W L P (moving.tower P) (moving.start P) (moving.step P)).range :
           Set (adelicTate I (Point (W.baseChange L)))) = V ∩ {x | ∀ l n, x.val l n ∈ H}))
    [IsAlgClosure K L]
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)

    {N : Type} [AddCommGroup N] [Module T₀ N]
    (s : Module.Basis (Fin 2) T₀ N)
    (pp : PeriodPair) (periods : Set.range reference.Λ = (pp.lattice : Set ℂ))
    [((W₀.baseChange L).baseChange ℂ).toAffine.IsElliptic]
    (Tgraph : Bool × Bool → MvPolynomial Bool L) (haGraph : represents liftCurve Tgraph α)
    (X : Over (Spec (.of L))) [GrpObj X] [IsCommMonObj X]
    (bL : fieldRows X L ≃+ (W₀.baseChange L).Point)
    (bC : fieldRows X ℂ ≃+ ((W₀.baseChange L).baseChange ℂ).Point)
    (g : X ⟶ X) [IsMonHom g]
    (cast : ∀ y, Point.baseChange (W' := W₀.baseChange L) L ℂ (bL y) =
      bC (towerPoints L L ℂ X y))
    (action : ∀ (eq : liftCurve = W₀.baseChange L) y,
      (eq ▸ α : AddMonoid.End (W₀.baseChange L).Point) (bL y) = bL (mapFieldPoints g y))
    (j : Spec (.of (W₀.baseChange L).CoordinateRing) ⟶ X.left) [IsOpenImmersion j]
    (o : Spec (.of L) ⟶ X.left)
    (outside : Disjoint (Set.range o) (Set.range j))
    (hj : j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap L (W₀.baseChange L).CoordinateRing)))
    (chart : ∀ P, (traceCanonicalChart (algebraMap L ℂ) (W₀.baseChange L) j
      ((W₀.baseChange L).baseChange ℂ) rfl o outside).point P = (bC.symm P).toMul.left)
    [DecidableEq liftCurve.toAffine.FunctionField] 
    (pull : liftCurve.toAffine.FunctionField →ₐ[L] liftCurve.toAffine.FunctionField)
    (hu : ∃ chart : TraceAtlas liftCurve.toAffine, tracePullEval chart α pull)
    (act : transportCohomRealizes liftCurve liftCurve pull cohom)

    (orient : 0 < (reference.Λ (1,0) / reference.Λ (0,1)).im)
    (std : ∀ v ∉ pp.lattice,
      ∃ hn : (markedShort (((W₀.baseChange L).baseChange ℂ).c₄/12) (((W₀.baseChange L).baseChange ℂ).c₆/216)).Nonsingular
        (℘[pp] v) (℘'[pp] v / 2),
      entry75ShortEquiv ((W₀.baseChange L).baseChange ℂ) (reference.exp v) = .some _ _ hn)
    (s' : Module.Basis (Fin 2) T₀ N)
    (alg : ∀ i j, LinearMap.toMatrix s' s (LinearMap.id : N →ₗ[T₀] N) i j ∈ Set.range (algebraMap L T₀))
    (a : ℤ) (ha : a ≠ 0) (logs : I → Fin 2 → T₀) (heights : PairIndex I → T₀)
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
     (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (U V : Matrix (Fin 2) (Fin 2) ℂ) (mark : MarkIndex I (PairIndex I) → ℂ)
    (hu : U.det ≠ 0) (hd : V.det = 1)
    (data :
      ∀ (p : MvPolynomial (MarkIndex I (PairIndex I) ⊕ (Fin 2 × Fin 2)) ℚ)
        (anchor : MarkIndex I (PairIndex I) ⊕ Fin 5 → ℕ), anchorValue p anchor ≠ 0 →
        let k := 2 * degreeBound p
        let d := (Fintype.card (Col I (PairIndex I)))^k
        let w := tensorPower k (rawFrame U V mark)
        let word : FrameWord I (PairIndex I) k := fun _ => .scalar
        let initial := symmetryForms (Col I (PairIndex I)) k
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
            letI : ∀ j, Mono (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (windowMilneKernel (model j)).1
            letI : ∀ j, IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (model j).hinc
            chosenWindowNodes W W₀ reference moving G E R f u v sq (WindowTorus.waveComult K) (fun j => (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc)) (fun j => (windowMilneKernel (model j)).2.1) (fun j => (windowMilneKernel (model j)).2.2) U V mark k b word initial j q pool hdv ∧
            ∃ (D : ℕ) (cost : ℝ) (α β C D₀ : ℝ) (ef ep en nv cap : ℕ),
              0 < β ∧ 0 ≤ C ∧ β+C+3 < D₀ ∧ 0 < D ∧ 0 < α ∧ α < 1/(b:ℝ) ∧ ∀ᶠ r in atTop,
              prevBits b r (j r) ≤ (m r)^3 →
              ∀ v ∈ equationSpace ℂ (F r), ‖w - v‖ ≤ ((2:ℝ)^((m r / 2)^5))⁻¹ →
              ∀ h : ∀ i, anchor i < (m r)^D,
              ∃ (c : Node I (PairIndex I) ((m r)^D) → Cross I (PairIndex I) ℂ) (c₀ z : Cross I (PairIndex I) T₀),
                WindowDyadicRows prime place k ef ep en nv cap β C D₀ cost
                  (upperQ α (m r) (degree b r (j r)))
              p (scaledMarks (a : T₀) logs heights) Bp U (F r) (m r) (fun i => ⟨anchor i,h i⟩) c c₀ z) ,
    entry75SumStatement L (LinearMap.toMatrix s' s' ((LinearMap.toMatrix s s).symm Φ.transpose)).transpose ((((d:ℤ)+1-b):ℤ):L) (d:L) (originalMarks logs heights) ∧
    entry75PlainStatement L (LinearMap.toMatrix s' s' ((LinearMap.toMatrix s s).symm Φ.transpose)).transpose ((((d:ℤ)+1-b):ℤ):L) (d:L) := by

  intro I K _ _ _ _ _ _ _ _ W W₀ _ href _ _ reference moving _ _ G _ _ _
  intro _ n hn E skew unit P R S f u v sq _ _ _ _ _ hb₀ hb₁ emb _ hemb pole model
  letI : ∀ j, Mono (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (windowMilneKernel (model j)).1
  letI : ∀ j, IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (model j).hinc
  intro hgA hgB hetA hetB proj weilA weilB comparison D
  intro image indep bertrand _ ball N _ _ s pp periods _ Tgraph haGraph X _ _ bL bC g _ cast action j _ o outside hj chart
  have nz : bC.toAddMonoidHom.comp ((mapFieldPoints (L:=ℂ) g).comp bC.symm.toAddMonoidHom) ≠ 0 := by
    intro he
    subst liftCurve
    obtain ⟨x,hx⟩ := hns 0
    rw [zero_smul] at hx
    obtain ⟨y,rfl⟩ := bL.surjective x
    have e := DFunLike.congr_fun he (bC (towerPoints L L ℂ X y))
    change bC (mapFieldPoints g (bC.symm (bC (towerPoints L L ℂ X y)))) = 0 at e
    rw [bC.symm_apply_apply] at e
    have nat : towerPoints L L ℂ X (mapFieldPoints g y) =
        mapFieldPoints g (towerPoints L L ℂ X y) :=
      congrArg Additive.ofMul (Category.assoc (towerArrow L L ℂ) y.toMul g).symm
    rw [← nat,← cast,← action rfl] at e
    change Point.baseChange (W' := W₀.baseChange L) L ℂ (α (bL y)) = 0 at e
    have ne : ∀ P : (W₀.baseChange L).Point, P ≠ 0 → Point.baseChange (W' := W₀.baseChange L) L ℂ P ≠ 0 := by
      intro P hp
      cases P with
      | zero => exact (hp rfl).elim
      | some => intro hn; contradiction
    exact ne _ hx e
  have rat := entry75SchemeRational (W₀.baseChange L) X bC g j o outside hj chart nz
  intro dec pull hp act orient std
  exact entry75LocalWindow liftCurve α cohom d b A prime Bp det Φ hΦ lift coeffs short hns
    W W₀ href reference moving G n hn E skew unit P R f u v sq hb₀ hb₁ emb hemb pole model
    hgA hgB hetA hetB proj weilA weilB comparison D image indep bertrand ball
    s pp periods Tgraph haGraph X bL bC g cast action rat pull hp act orient std

#print axioms entry75SchemeWindow
end Q484.JointCrystal


