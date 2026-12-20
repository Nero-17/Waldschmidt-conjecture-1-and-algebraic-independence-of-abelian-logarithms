import Q484.JointCrystal.Entry75ActualUniformWindow
import Q484.SingleCrystal.WindowDyadicRows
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
local instance entry75ChosenDyadicPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
open Q484.Criterion NumberField
open scoped TensorProduct PeriodPair Topology
attribute [local instance] WindowTorus.group WindowTorus.comm
theorem entry75ChosenDyadic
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
                WindowDyadicRows prime place k ef ep en nv cap β C D₀ cost
                  (upperQ α (m r) (degree b r (j r)))
              p (scaledMarks (a : T₀) logs heights) Bp U (F r) (m r) (fun i => ⟨anchor i,h i⟩) c c₀ z) ,
    entry75SumStatement L (LinearMap.toMatrix s' s' (entry75TargetColumn s (algebraMap L T₀) A Bp)).transpose ((((d:ℤ)+1-b):ℤ):L) (d:L) (originalMarks logs heights) ∧
    entry75PlainStatement L (LinearMap.toMatrix s' s' (entry75TargetColumn s (algebraMap L T₀) A Bp)).transpose ((((d:ℤ)+1-b):ℤ):L) (d:L) := by

  intro I K _ _ _ _ _ _ _ _ W W₀ _ href _ _ reference moving _ _ G _ _ _
  intro _ n hn E skew unit P R S f u v sq _ _ _ _ _ hb₀ hb₁ i _ _ zero ex J _ emb _
  intro hemb sections hgA hgB hetA hetB proj e alt comparison weil D pairings image H indep multiple maps
  intro rowProj nonCM complement relative _ ball N _ _ s
  intro pp periods fc _ Tgraph haGraph hfGraph multiplier dec chart pull hp act unifX unifY leg
  intro s' alg a ha logs heights Γ planes place _ _ U V mark hu hd data
  refine entry75ActualUniformWindow liftCurve α cohom d b A prime Bp det lift coeffs short hns
    W W₀ href reference moving G n hn E skew unit P R f u v sq hb₀ hb₁ i zero ex
    emb hemb sections hgA hgB hetA hetB proj e alt comparison weil D pairings image H indep multiple maps
    rowProj nonCM complement relative ball s pp periods fc Tgraph haGraph hfGraph multiplier
    chart pull hp act unifX unifY leg s' alg a ha logs heights planes place U V mark hu hd ?_
  intro p anchor nz k d' w word initial b' hk hb l j q pool hsize hdegree hsel heq hlim hlo F m N'
  intro hscale hbound _ _ hdv
  have hh := data p anchor nz hk hb j q pool hsize hdegree hsel heq hlim hlo hscale hbound hdv
  refine ⟨hh.1,?_⟩
  obtain ⟨D',cost,a',β,C,D₀,ef,ep,en,nv,cap,hβ,hC,hD₀,hD',ha',hlt,hrows⟩ := hh.2
  refine ⟨D',cost,a',β,C,D₀,ef,ep,en,nv,cap,hβ,hC,hD₀,hD',ha',hlt,?_⟩
  filter_upwards [hrows] with r hr
  intro bits v' hv near bound
  obtain ⟨c,c₀,z,hz⟩ := hr bits v' hv near bound
  refine ⟨c,c₀,z,?_⟩
  intro lt vec hvec he close
  exact DyadicEndpointInput.wave prime place k ef ep en nv cap β C D₀ cost
    (upperQ a' (m r) (degree b' r (j r))) (m r) _ (hz lt vec hvec he close)

#print axioms entry75ChosenDyadic
end Q484.JointCrystal


