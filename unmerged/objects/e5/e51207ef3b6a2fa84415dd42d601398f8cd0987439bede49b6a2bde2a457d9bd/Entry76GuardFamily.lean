import Q484.Katz.Entry76IdealFamily
import Q484.JointCrystal.Entry75GuardWindow
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Katz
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
local instance entry76GuardPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
open Q484.Criterion NumberField
open scoped TensorProduct PeriodPair Topology
attribute [local instance] WindowTorus.group WindowTorus.comm
variable (L : Type) [Field L] [CharZero L] [DecidableEq L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L]
  (prime : ℕ) [Fact prime.Prime]
  {T₀ : Type} [NormedField T₀] [CharZero T₀] [Algebra L T₀] [IsScalarTower ℚ L T₀] [IsAlgClosed T₀]

open Q484.HeightFull
attribute [local instance] ActionMilneModel.hinc
open Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Arch Q484.Local Q484.AddChange Q484.FourierCut
attribute [local instance] modeLabelsFintype
inductive Entry76Guard : Matrix (Fin 2) (Fin 2) T₀ → Prop where
  | mk
    (liftCurve : WeierstrassCurve L) [liftCurve.IsElliptic] (α : AddMonoid.End liftCurve.toAffine.Point)
    (cohom : Module.End L (transportH1 liftCurve)) (d b : ℕ) (A : Matrix (Fin 2) (Fin 2) L)
    (Bp : Matrix (Fin 2) (Fin 2) T₀)
    (det : Bp.det = 1)
    (Φ : Matrix (Fin 2) (Fin 2) T₀) (hΦ : Φ = Bp⁻¹ * A.map (algebraMap L T₀) * Bp)
    (lift : LiftShortAction liftCurve α A)
    (coeffs : ∀ (σ : L →+* ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℚ),
      C.det ≠ 0 → C * (algebraMap ℚ ℂ).mapMatrix X = σ.mapMatrix A * C →
      A.trace = (((d : ℤ) + 1 - b : ℤ) : L) ∧ A.det = (d : L) ∧
      ∀ n : ℤ, (A - (n : Matrix (Fin 2) (Fin 2) L)).det ≠ 0)

    (short : A = traceGauge (-(liftCurve.b₂/12)) * transportCohomMatrix liftCurve liftCurve cohom * traceGauge (liftCurve.b₂/12))
    (hns : ∀ n : ℤ, ∃ x, α x ≠ n • x)
    (I : Type) {K : Type} [LinearOrder I] [Fintype I]
  [Field K] [NumberField K]  [Algebra K L] [IsGalois K L] 
   [Algebra L ℂ] 
   [DecidableEq K] (W W₀ : WeierstrassCurve.Affine K) [W.IsElliptic] (href : W₀.map (algebraMap K L) = liftCurve)
  [Algebra K ℂ] [IsScalarTower K L ℂ]
  (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
  (A₀ : AbelianVariety K) (b₀ : A₀.pointsOver L ≃+ (W₀.baseChange L).Point)
  (c₀ : A₀.pointsOver ℂ ≃+ ((W₀.baseChange L).baseChange ℂ).Point)
  (A₁ : AbelianVariety K) (b₁ : A₁.pointsOver L ≃+ (W.baseChange L).Point)
  (c₁ : A₁.pointsOver ℂ ≃+ ((W.baseChange L).baseChange ℂ).Point)
  (T : Matrix (Fin 2) (Fin 2) T₀)
  (supply :
  letI : (W₀.baseChange L).IsElliptic := by
    change (W₀.map (algebraMap K L)).IsElliptic
    rw [href]
    infer_instance
  letI : ((W₀.baseChange L).baseChange ℂ).toAffine.IsElliptic := by
    change ((W₀.baseChange L).map (algebraMap L ℂ)).IsElliptic
    exact ⟨by rw [WeierstrassCurve.map_Δ]; exact (W₀.baseChange L).isUnit_Δ.map _⟩
  ∀ (reference : CurvePresentation W₀ L) (moving : CurvePresentation W L),
    reference.A = A₀ → HEq reference.b b₀ → HEq reference.c c₀ →
    moving.A = A₁ → HEq moving.b b₁ → HEq moving.c c₁ →
  ∀ Q : Prop, (∀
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
    (model₀ : entry75AffineModel W₀ reference.A.variety reference.b)
    (model₁ : entry75AffineModel W moving.A.variety moving.b)
    (emb : moving.A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion emb]
    (hemb : emb ≫ projection (Fin 3) K = moving.A.variety.hom)
    (pole : PairIndex I → schemePoints moving.A.variety (Over.mk (fieldSpecMap K ℂ)))
    (model : ∀ j, ActionMilneModel (f j) emb (pole j))
    (hgA : milneGoodModel moving.A) (hgB : milneGoodModel reference.A)
    (hetA : milneNormalization L moving.A) (hetB : milneNormalization L reference.A)
    (proj : ((fun k => moving.b (mapFieldPoints (u ≫ Pi.π (fun _ : I => moving.A.variety) k)
      (restrictPoints G (fieldPointArrow K L) R)))) =
      fun j => weierstrassBasePoint W L (P j))
    (weilA : WindowWeil W L)
    (same : ∀ N hn (g : L ≃ₐ[K] L),
      (reference.betti.finiteMatrix N hn g).det = (moving.betti.finiteMatrix N hn g).det)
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
      (moving.betti.sameDetTate reference.betti (moving.betti.weilDetOfPerfect reference.betti (weilA.pairings (entry75MilneReference moving.betti reference.betti weilA same) moving.betti reference.betti))).range.FiniteIndex)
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
    (Tgraph : Bool × Bool → MvPolynomial Bool L) (haGraph : represents liftCurve Tgraph α)
    (X : Over (Spec (.of L))) [GrpObj X] [IsCommMonObj X]
    (bL : fieldRows X L ≃+ (W₀.baseChange L).Point)
    (bC : fieldRows X ℂ ≃+ ((W₀.baseChange L).baseChange ℂ).Point)
    (g : X ⟶ X) [IsMonHom g]
    (action : ∀ (eq : liftCurve = W₀.baseChange L) y,
      (eq ▸ α : AddMonoid.End (W₀.baseChange L).Point) (bL y) = bL (mapFieldPoints g y))
    (j : Spec (.of (W₀.baseChange L).CoordinateRing) ⟶ X.left) [IsOpenImmersion j]
    (o : Spec (.of L) ⟶ X.left)
    (outside : Disjoint (Set.range o) (Set.range j))
    (hj : j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap L (W₀.baseChange L).CoordinateRing)))
    (ho : o = (0 : fieldRows X L).toMul.left)
    (coordL : ∀ (y : fieldRows X L) (v : (W₀.baseChange L).CoordinateRing →+* L),
      y.toMul.left = Spec.map (CommRingCat.ofHom v) ≫ j →
      affineCoords (W₀.baseChange L) (bL y) = v ∘ traceRingCoords (W₀.baseChange L))
    (coordC : ∀ (y : fieldRows X ℂ) (v : (W₀.baseChange L).CoordinateRing →+* ℂ),
      y.toMul.left = Spec.map (CommRingCat.ofHom v) ≫ j →
      affineCoords ((W₀.baseChange L).baseChange ℂ) (bC y) = v ∘ traceRingCoords (W₀.baseChange L))
    [DecidableEq liftCurve.toAffine.FunctionField] 
    (pull : liftCurve.toAffine.FunctionField →ₐ[L] liftCurve.toAffine.FunctionField)
    (hu : ∃ chart : TraceAtlas liftCurve.toAffine, tracePullEval chart α pull)
    (act : transportCohomRealizes liftCurve liftCurve pull cohom)

    (s' : Module.Basis (Fin 2) T₀ N)
    (alg : ∀ i j, LinearMap.toMatrix s' s (LinearMap.id : N →ₗ[T₀] N) i j ∈ Set.range (algebraMap L T₀))
    (a : ℤ) (ha : a ≠ 0) (logs : I → Fin 2 → T₀) (heights : PairIndex I → T₀)
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
     (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    {Aπ : Type} [AddCommGroup Aπ] (Dchart : WindowTowerChart Aπ I)
    (βbase : I → Fin 2 → ℂ) (γ₀ : PairIndex I → ℂ)
    (g₂ : I ⊕ (Bool × Fin 2) → K) (Y : ∀ i, (Labels (upperMarks (I := I))) i → K) (imag : K)
    (Csample ε : ℝ) (hsample : 0 ≤ Csample) (hε : 0 < ε) (poleCount recvCount awayCount : ℕ)
    (ground : entry75GroundData W W₀ reference moving G R f u v sq emb hemb pole model place Dchart βbase γ₀ g₂ Y imag prime Csample poleCount recvCount awayCount)
    (data :
      ∀ (p : MvPolynomial (MarkIndex I (PairIndex I) ⊕ (Fin 2 × Fin 2)) ℚ)
        (anchor : MarkIndex I (PairIndex I) ⊕ Fin 5 → ℕ), anchorValue p anchor ≠ 0 →
        let k := 2 * degreeBound p
        let d := (Fintype.card (Col I (PairIndex I)))^k
        let w := tensorPower k (rawFrame Dchart.Ω₀.adjugate (manyNodeSplitB Dchart.Ω₀ Dchart.Ω₁) (manyNodeFrameMark βbase γ₀))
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
              0 < β → 0 ≤ C → β+C+3 < D₀ → 0 < D → 0 < α → α < 1/(b:ℝ) → 0 ≤ r₀ → 2 ≤ cap →
              (∀ᶠ r in atTop, prevBits b r (j r) ≤ (m r)^3 →
              ∀ v ∈ equationSpace ℂ (F r), ‖w - v‖ ≤ ((2:ℝ)^((m r / 2)^5))⁻¹ →
              ∀ h : ∀ i, anchor i < (m r)^D,
              ∃ (c : Node I (PairIndex I) ((m r)^D) → Cross I (PairIndex I) ℂ) (c₀ z : Cross I (PairIndex I) T₀),
                let y : Node I (PairIndex I) ((m r)^D) := fun i => ⟨anchor i,h i⟩
                let sub := equationSpace ℂ (F r)
                let form := frameForm (Q484.JointCrystal.coeff p)
                let jet := physicalJet k Dchart.Ω₀.adjugate c (gridValue p) y
                sub ⊓ LinearMap.ker form.toLinearMap < sub →
                ∀ vv : Node I (PairIndex I) ((m r)^D) → FrameTensor I (PairIndex I) k,
                (∀ i, vv i ∈ sub) → (∀ i, form (vv i) = 0) →
                (∀ i, ‖jet i - vv i‖ ≤ ((2:ℝ)^((m r)^4))⁻¹) →
                entry75GuardEstimates prime place k en nv cap β C D₀ cost α r₀ (m r) (degree b r (j r)) ↥(M r)
                  (receivingJet p (scaledMarks (a : T₀) logs heights) Bp c₀ z y =
                    Q484.Readout.pureCoordinates k (jetDirection I (PairIndex I) T₀))) → goal) → goal),
    T = LinearMap.toMatrix s' s' ((LinearMap.toMatrix s s).symm Φ.transpose) → Q) → Q) :
    Entry76Guard T

theorem Entry76Guard.ideal {T : Matrix (Fin 2) (Fin 2) T₀} (src : Entry76Guard L prime T) :
    ∃ t d : L, entry75PlainStatement L T.transpose t d := by
  cases src with
  | mk liftCurve α cohom d b A Bp det Φ hΦ lift coeffs short hns I W W₀ href lattice uniform A₀ b₀ c₀ A₁ b₁ c₁ _ supply =>
    obtain ⟨reference,moving,hr,hrb,hrc,hm,hmb,hmc,win⟩ :=
      entry75GuardWindow (T₀:=T₀) (I:=I) liftCurve α cohom d b A prime Bp det Φ hΦ lift coeffs short hns
        W W₀ href lattice uniform A₀ b₀ c₀ A₁ b₁ c₁
    refine supply reference moving hr hrb hrc hm hmb hmc _ ?_
    intro _ _ G _ _ _ _ n hn E skew unit P R S f u v sq _ _ _ _ _ model₀ model₁ emb _ hemb pole model
    intro hgA hgB hetA hetB proj weilA same comparison D
    intro image indep bertrand _ ball N _ _ s Tgraph haGraph X _ _ bL bC g _ action j _ o outside hj ho coordL coordC
    intro dec pull hp act s' alg a ha logs heights Γ planes place _ _ Aπ _ Dchart βbase γ₀ g₂ Y imag Csample ε hsample hε poleCount recvCount awayCount ground data eq
    rw [eq]
    exact ⟨_,_,(win G n hn E skew unit P R f u v sq model₀ model₁ emb hemb pole model
      hgA hgB hetA hetB proj weilA same comparison D image indep bertrand ball
      s Tgraph haGraph X bL bC g action j o outside hj ho coordL coordC pull hp act s' alg
      a ha logs heights planes place Dchart βbase γ₀ g₂ Y imag Csample ε hsample hε poleCount recvCount awayCount ground data).2⟩
#print axioms Entry76Guard.ideal
end Q484.Katz

namespace Q484.Katz.ModelData
section
open scoped Classical
open WeierstrassCurve
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency true
variable {p : ℕ} [Fact p.Prime]
variable (G : ModelData (algebraicClosure ℚ (PadicComplex p)) (PadicComplex p))

local instance entry76GuardClosed (q : ℕ) [Fact q.Prime] :
    IsAlgClosed (algebraicClosure ℚ (PadicComplex q)) :=
  (IsAlgClosed.algebraicClosure_eq_bot_iff _ (PadicComplex q)).mp
    (algebraicClosure.algebraicClosure_eq_bot ℚ (PadicComplex q))

def entry76GuardData : Prop := ∀ x y, G.family.admissible x y →
  Entry76Guard (algebraicClosure ℚ (PadicComplex p)) p (G.frobenius (shortModel x y))

theorem entry76_guard_ideals (src : G.entry76GuardData) : G.entry76Ideals :=
  fun x y ha => Entry76Guard.ideal _ _ (src x y ha)

theorem entry76_guard_family (hp : 5 ≤ p)
    (src : G.entry76GuardData) (formula : G.Mohajer71)
    (R : WeierstrassCurve (PadicComplex p) → Type*) [∀ W, Ring (R W)]
    (act : ∀ W, R W →+* AddMonoid.End W.toAffine.Point)
    (geometry : ∀ (W : WeierstrassCurve (PadicComplex p)) [W.IsElliptic],
      entry76Geometry W (act W))
    (sb83 : ∀ (W : WeierstrassCurve (PadicComplex p)) [W.IsElliptic], G.ordinary W → G.value W = 0 →
      W.j ≠ 0 → W.j ≠ 1728 → Function.Surjective (Int.cast : ℤ → R W))
    (sb810 : ∀ j k : (PadicComplex p), G.family.zeroAt j → G.family.zeroAt k → j ≠ k →
      geometricIsogeny j k → IsAlgebraic ℚ j ∧ IsAlgebraic ℚ k)
    (sb86 : ¬ geometricIsogeny (0 : (PadicComplex p)) 1728 ∧ ¬ geometricIsogeny (1728 : (PadicComplex p)) 0) :
    (∀ (W : WeierstrassCurve (PadicComplex p)) [W.IsElliptic] (u : (PadicComplex p)ˣ),
      IsAlgebraic ℚ W.a₁ → IsAlgebraic ℚ W.a₂ → IsAlgebraic ℚ W.a₃ →
      IsAlgebraic ℚ W.a₄ → IsAlgebraic ℚ W.a₆ → IsAlgebraic ℚ (u : (PadicComplex p)) →
      (∀ (V : WeierstrassCurve (PadicComplex p)) [V.IsElliptic], V.j = W.j → G.ordinary V) →
      (∀ (V : WeierstrassCurve (PadicComplex p)) [V.IsElliptic], V.j = W.j →
        Function.Surjective (Int.cast : ℤ → R V)) →
      ∃ (e : VariableChange (PadicComplex p)) (x y : (PadicComplex p)), e.u = u ∧ e • W = shortModel x y ∧
        independentValues (K:=(PadicComplex p)) (algebraicClosure ℚ (PadicComplex p)) (G.frobenius (e • W)) (G.value (e • W))) ∧
    (∀ j : (PadicComplex p), G.family.zeroAt j ↔ G.ordinary (entry76Curve j) ∧ G.value (entry76Curve j) = 0) ∧
    (∀ j : (PadicComplex p), G.family.zeroAt j → j = 0 ∨ j = 1728 ∨ Transcendental ℚ j) ∧
    ∀ j k : (PadicComplex p), G.family.zeroAt j → G.family.zeroAt k → j ≠ k → ¬ geometricIsogeny j k :=
  G.entry76_ideal_family hp (G.entry76_guard_ideals src) formula R act geometry sb83 sb810 sb86
#print axioms entry76_guard_family
end

open scoped Classical
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
set_option maxHeartbeats 1800000
variable (G : ModelData (algebraicClosure ℚ (PadicComplex 11)) (PadicComplex 11))

theorem entry76_guard_disc
    (src : G.entry76GuardData) (formula : G.Mohajer71)
    (R : WeierstrassCurve (PadicComplex 11) → Type*) [∀ W, Ring (R W)]
    (act : ∀ W, R W →+* AddMonoid.End W.toAffine.Point)
    (geometry : ∀ (W : WeierstrassCurve (PadicComplex 11)) [W.IsElliptic],
      entry76Geometry W (act W))
    (sb83 : ∀ (W : WeierstrassCurve (PadicComplex 11)) [W.IsElliptic], G.ordinary W → G.value W = 0 →
      W.j ≠ 0 → W.j ≠ 1728 → Function.Surjective (Int.cast : ℤ → R W))
    (example77 : ∃! j : ℚ_[11], mohaDisc G.family j) :
    ∃! j : ℚ_[11], mohaDisc G.family j ∧ G.elevenZeroAt j ∧ Transcendental ℚ j :=
  G.entry76_ideal_disc (G.entry76_guard_ideals src) formula R act geometry sb83 example77
#print axioms entry76_guard_disc
end Q484.Katz.ModelData







