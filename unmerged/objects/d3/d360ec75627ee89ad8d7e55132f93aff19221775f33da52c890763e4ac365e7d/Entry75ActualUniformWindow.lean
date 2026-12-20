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
local instance entry75ActualUniformWindowPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
open Q484.Criterion NumberField
open scoped TensorProduct PeriodPair Topology
attribute [local instance] WindowTorus.group WindowTorus.comm
theorem entry75ActualUniformWindow
    {L : Type} [Field L] [CharZero L] [DecidableEq L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L]
    (liftCurve : WeierstrassCurve L) [liftCurve.IsElliptic] (α : AddMonoid.End liftCurve.toAffine.Point)
    (cohom : Module.End L (transportH1 liftCurve)) (d b : ℕ) (A : Matrix (Fin 2) (Fin 2) L) (prime : ℕ) [Fact prime.Prime]
    {T₀ : Type} [NormedField T₀] [CharZero T₀] [Algebra L T₀] [IsScalarTower ℚ L T₀] [IsAlgClosed T₀]
    (Bp : Matrix (Fin 2) (Fin 2) T₀)
    (det : Bp.det = 1)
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
    (i : ∀ j, schemeTorus K Unit ⟶ S j) [∀ j, Mono (i j)] [∀ j, IsMonHom (i j)]
    (zero : ∀ j, i j ≫ f j = 1)
    (ex : ∀ j U (a : U ⟶ S j), a ≫ f j = 1 → ∃ b, b ≫ i j = a)
    {J : Type} [Fintype J]
    (emb : moving.A.variety.left ⟶ space J K) [IsClosedImmersion emb]
    (hemb : emb ≫ projection J K = moving.A.variety.hom)
    (sections : ∀ j (a : moving.A.variety.left), ∃ V : moving.A.variety.left.Opens, a ∈ V ∧
      ∃ s : openSource moving.A.variety V ⟶ S j, s ≫ f j = openArrow moving.A.variety V)
    (hgA : milneGoodModel moving.A) (hgB : milneGoodModel reference.A)
    (hetA : milneNormalization L moving.A) (hetB : milneNormalization L reference.A)
    (proj : ((fun k => moving.b (mapFieldPoints (u ≫ Pi.π (fun _ : I => moving.A.variety) k)
      (restrictPoints G (fieldPointArrow K L) R)))) =
      fun j => weierstrassBasePoint W L (P j))
    (e : ∀ l : Nat.Primes, killedBy l.val (Point (W.baseChange L)) →+ (killedBy l.val (Point (W.baseChange L)) →+ killedBy l.val (Additive Lˣ)))
    (alt : ∀ l v, e l v v = 0)
    (comparison : ∀ l : Nat.Primes, ∀ (x y : killedBy l.val (Point (W.baseChange L))),
      x.val = (periodTower W L moving.betti.exp moving.betti.Λ moving.betti.hexp moving.betti.hinj moving.betti.exactness moving.betti.ha).val l 0 0 →
      y.val = (periodTower W L moving.betti.exp moving.betti.Λ moving.betti.hexp moving.betti.hinj moving.betti.exactness moving.betti.ha).val l 0 1 →
      algebraMap L ℂ (((e l x y).val.toMul) : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((-E 0 1 : ℤ) : ℂ) / l.val))
    (weil : ∀ l : Nat.Primes, ∀ (g : (weierstrassKernel W L l.val)) v w, torsionTranslate l.val g (e l v w) =
      e l (torsionTranslate l.val g v) (torsionTranslate l.val g w))
    (D : ∀ l : Nat.Primes, ∀ j : PairIndex I, CurveRigidGeometry l.val (weierstrassBasePoint W L (P j.val.2))
      ⟨moving.tower P l 0 j.val.2, moving.start P l j.val.2⟩
      (weierstrassKernel_base W L l.val (P j.val.2)) (curveTorusInjection L (curve_torus_multiplication K (WindowTorus.waveComult K)) (i j)) (moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))) (e l))

    (pairings : ∀ (p : Nat.Primes) (n : ℕ), PerfectWeil W L (p.val^n) ∧ PerfectWeil W₀ L (p.val^n))
    (image : (moving.betti.tate.range.FiniteIndex ∧
      ∃ A : ∀ p : Nat.Primes, Mat2 ℚ_[p.val],
        (∀ (p : Nat.Primes) (t : ℚ_[p.val]), A p ≠ t • (1 : Mat2 ℚ_[p.val])) ∧
        ∀ p g, A p * (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (reference.betti.tate g p).val =
          (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (reference.betti.tate g p).val * A p) ∨
      (moving.betti.sameDetTate reference.betti (moving.betti.weilDetOfPerfect reference.betti pairings)).range.FiniteIndex)
    (H : AddSubgroup (I → (Point (W.baseChange L))))
    (indep : LinearIndependent ℤ P)
    (multiple : ∃ m : ℕ, 0 < m ∧ m • (fun i => weierstrassBasePoint W L (P i)) ∈ H)
    (maps : AddSubgroup ((I → (Point (W.baseChange L))) →+ (Point (W.baseChange L))))
    (rowProj : ∀ i, detectorProjection i ∈ maps)
    (nonCM : ∀ f ∈ maps, ∀ i : I, ∃ n : ℤ, ∀ z : (Point (W.baseChange L)), f (Pi.single i z) = n • z)
    (complement : H ≠ ⊤ → ∃ (D : AddSubgroup (I → (Point (W.baseChange L)))) (n : ℕ)
      (u : (I → (Point (W.baseChange L))) →+ (H × D)), 0 < n ∧
      (∀ (a : H) (b : D), u ((a : I → (Point (W.baseChange L))) + (b : I → (Point (W.baseChange L)))) = n • (a,b)) ∧
      ∀ i : I, ((detectorProjection i).comp H.subtype).comp
        ((AddMonoidHom.fst H D).comp u) ∈ maps)
    (relative : letI : TopologicalSpace (Point (W.baseChange L)) := ⊥
                ∃ V : Set (adelicTate I (Point (W.baseChange L))), IsOpen V ∧
                  ((adelicKummerMap W L P (moving.tower P) (moving.start P) (moving.step P)).range : Set (adelicTate I (Point (W.baseChange L)))) =
                    V ∩ {x | ∀ l n, x.val l n ∈ H})
    [IsAlgClosure K L]
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)

    {N : Type} [AddCommGroup N] [Module T₀ N]
    (s : Module.Basis (Fin 2) T₀ N)
    (pp : PeriodPair) (periods : Set.range reference.Λ = (pp.lattice : Set ℂ))
    (fc : AddMonoid.End ((W₀.baseChange L).baseChange ℂ).Point)
    [((W₀.baseChange L).baseChange ℂ).toAffine.IsElliptic]
    (Tgraph : Bool × Bool → MvPolynomial Bool L)
    (haGraph : represents liftCurve Tgraph α)
    (hfGraph : represents ((W₀.baseChange L).baseChange ℂ) (MvPolynomial.map (algebraMap L ℂ) ∘ Tgraph) fc)
    (multiplier : ∃ t : ℂ, ∀ z, reference.exp (t*z) = fc (reference.exp z))

    [DecidableEq liftCurve.toAffine.FunctionField] (chart : TraceAtlas liftCurve.toAffine)
    (pull : liftCurve.toAffine.FunctionField →ₐ[L] liftCurve.toAffine.FunctionField)
    (hu : tracePullEval chart α pull)
    (act : transportCohomRealizes liftCurve liftCurve pull cohom)
    (unifX : ∀ v ∉ pp.lattice, affineCoords ((W₀.baseChange L).baseChange ℂ) (reference.exp v) false =
      ℘[pp] v - algebraMap L ℂ (liftCurve.b₂/12))
    (unifY : ∀ v ∉ pp.lattice, 2*affineCoords ((W₀.baseChange L).baseChange ℂ) (reference.exp v) true +
      algebraMap L ℂ liftCurve.a₁*affineCoords ((W₀.baseChange L).baseChange ℂ) (reference.exp v) false +
      algebraMap L ℂ liftCurve.a₃ = ℘'[pp] v)
    (leg : tracePeriodZeta pp (reference.Λ (0,1) / 2) * (reference.Λ (1,0) / 2) -
      tracePeriodZeta pp (reference.Λ (1,0) / 2) * (reference.Λ (0,1) / 2) =
        Real.pi * Complex.I / 2)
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
            chosenWindowNodes W W₀ reference moving G E R f u v sq (WindowTorus.waveComult K) i zero ex U V mark k b word initial j q pool hdv ∧
            ∃ (D : ℕ) (cost : ℝ) (α β C D₀ : ℝ) (ef ep en nv cap : ℕ),
              0 < β ∧ 0 ≤ C ∧ β+C+3 < D₀ ∧ 0 < D ∧ 0 < α ∧ α < 1/(b:ℝ) ∧ ∀ᶠ r in atTop,
              prevBits b r (j r) ≤ (m r)^3 →
              ∀ v ∈ equationSpace ℂ (F r), ‖w - v‖ ≤ ((2:ℝ)^((m r / 2)^5))⁻¹ →
              ∀ h : ∀ i, anchor i < (m r)^D,
              ∃ (c : Node I (PairIndex I) ((m r)^D) → Cross I (PairIndex I) ℂ) (c₀ z : Cross I (PairIndex I) T₀),
                WindowWaveRows prime place k ef ep en nv cap β C D₀ cost
                  (upperQ α (m r) (degree b r (j r)))
              p (scaledMarks (a : T₀) logs heights) Bp U (F r) (m r) (fun i => ⟨anchor i,h i⟩) c c₀ z) ,
    entry75SumStatement L (LinearMap.toMatrix s' s' (entry75TargetColumn s (algebraMap L T₀) A Bp)).transpose ((((d:ℤ)+1-b):ℤ):L) (d:L) (originalMarks logs heights) ∧
    entry75PlainStatement L (LinearMap.toMatrix s' s' (entry75TargetColumn s (algebraMap L T₀) A Bp)).transpose ((((d:ℤ)+1-b):ℤ):L) (d:L) := by

  intro I K _ _ _ _ _ _ _ _ W W₀ _ href _ _ reference moving _ _ G _ _ _
  intro _ n hn E skew unit P R S f u v sq _ _ _ _ _ hb₀ hb₁ i _ _ zero ex J _ emb _
  intro hemb sections hgA hgB hetA hetB proj e alt comparison weil D pairings image H indep multiple maps
  intro rowProj nonCM complement relative _ ball N _ _ s
  intro pp periods fc _ Tgraph haGraph hfGraph multiplier dec chart pull hp act unifX unifY leg
  obtain ⟨h,h0,hlift,cont,hd0⟩ := entry75ScalarLift reference.exp fc multiplier
  have hd' := entry75ExpDerivative reference.exp reference.Λ reference.exactness pp periods fc h h0 hlift cont (deriv h 0) hd0.hasDerivAt
  have hf := entry75ComplexLift reference.exp fc _ h h0 hlift hd'
  have ne : fc ≠ 0 := by
    unfold represents at hfGraph
    letI := infinite_affine_points ((W₀.baseChange L).baseChange ℂ)
    obtain ⟨P,hP⟩ := (show ∀ᶠ P in cofinite, fc P ≠ 0 from hfGraph.mono fun _ hP => hP.2.2.1).exists
    exact fun eq => hP (by rw [eq]; rfl)
  have ker (z : ℂ) : reference.exp z = 0 ↔ z ∈ pp.lattice := by
    change _ ↔ z ∈ (pp.lattice : Set ℂ)
    rw [← periods]
    exact reference.exactness z
  have exgood : ∃ z, reference.exp z ≠ 0 ∧ reference.exp (deriv h 0*z) ≠ 0 := by
    have exy : ∃ y, fc y ≠ 0 := by
      by_contra! he
      exact ne (AddMonoidHom.ext he)
    obtain ⟨y,hy⟩ := exy
    obtain ⟨z,rfl⟩ := reference.hexp y
    exact ⟨z,fun he => hy (by rw [he,map_zero]),fun he => hy ((hf z).symm.trans he)⟩
  have base : liftCurve.map (algebraMap L ℂ) = ((W₀.baseChange L).baseChange ℂ) := by
    rw [← href]
    rfl
  obtain ⟨ev,add,mul,const,pointX,pointY,pointB,pointD⟩ := entry75EvalComplex liftCurve _ base
  obtain ⟨t,ht',hω,regular⟩ := entry75UniformMultiplier liftCurve chart α pull hp Tgraph haGraph
    ((W₀.baseChange L).baseChange ℂ) fc hfGraph reference.exp pp ker (deriv h 0) hf exgood ev
    add mul const pointX pointY pointB pointD unifX unifY
  obtain ⟨quasi,closed,hζ,dz⟩ := entry75PeriodZeta reference.exp reference.Λ reference.exactness pp periods
  have legendre := entry75HalfLegendre reference.exp reference.Λ quasi reference.hinj
    reference.exactness (tracePeriodZeta pp) (trace_period_zeta_neg pp) hζ leg
  intro s' alg a ha logs heights Γ planes place _ _ U V mark hu hd data
  obtain ⟨hol,ht,err,diff⟩ := entry75Differential liftCurve pull cohom act A short t hω reference.exp (tracePeriodZeta pp) (fun z => ℘[pp] z) dz (fun x => regularEval reference.exp (ev x)) regular
  rw [← ht',← ht] at hf exgood
  have nz : algebraMap L ℂ (A 0 0) ≠ 0 := by
    obtain ⟨z,_,hn⟩ := exgood
    intro hz
    exact hn (by rw [hz,zero_mul,map_zero])
  have count : Set.Countable {z | reference.exp z = 0} := by
    apply (Set.countable_range reference.Λ).mono
    exact fun z hz => (reference.exactness z).mp hz
  obtain ⟨error,he⟩ := entry75QuasiPrimitive reference.exp count closed _ _ _ nz (tracePeriodZeta pp) err diff
  obtain ⟨X,sep,nat⟩ := entry75PresentationPeriods W₀ reference liftCurve href cohom A short
    quasi hol fc ne hf (tracePeriodZeta pp) error hζ he (-1) (by decide) legendre
  let base := Pi.basisFun ℚ (Fin 2)
  let bettiAction := ((LinearMap.toMatrix base base).symm (X.map (Int.castRingHom ℚ)))
  obtain ⟨cmp,natural⟩ := entry75BettiPairing liftCurve base cohom bettiAction
    (entry75PeriodBilinear liftCurve (entry75PeriodShort liftCurve) base (entry75LatticePeriods reference.Λ quasi))
    sep nat
  refine entry75StationComparisonOutput liftCurve α d b A lift coeffs s
    (entry75TargetColumn s (algebraMap L T₀) A Bp) Bp det
    (by rw [entry75TargetColumn_matrix, Matrix.transpose_transpose]) base bettiAction cmp
    (fun [inst : DecidableEq liftCurve.toAffine.FunctionField] =>
      @entry75BettiOne L (Fin 2 → ℚ) _ _ _ _ _ _ _ liftCurve _ α Tgraph haGraph bettiAction cmp dec chart pull cohom hp act natural inst)
    s' alg a ha logs heights planes (-E 0 1) U V mark hu hd ?_
  exact chosen_curve_wave W W₀ reference moving G n hn E skew unit P R f u v sq hb₀ hb₁
    i zero ex emb hemb sections hgA hgB hetA hetB proj e alt comparison weil D
    pairings image H indep multiple maps rowProj nonCM complement
    relative ball prime place (scaledMarks (a : T₀) logs heights) Bp U V mark hu (by rw [hd]; exact one_ne_zero) data

#print axioms entry75ActualUniformWindow
end Q484.JointCrystal
