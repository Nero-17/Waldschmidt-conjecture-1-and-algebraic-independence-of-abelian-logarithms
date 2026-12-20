import Q484.Katz.Entry76Rows
import Q484.Katz.Entry76ReferenceWave
import Q484.Katz.Entry76ReferenceStation
import Q484.SingleCrystal.CurveActualWave
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Katz
open Q484.JointCrystal Q484.CrystalFull
open Q484.Height Q484.Division
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] WindowTorus.group WindowTorus.comm
attribute [local instance] weierstrassKernelAction weierstrassKernelUnits
open Filter Q484.Mixed Q484.Projection.ProjectiveChart

variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L] 
  [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  [CharZero L] [DecidableEq K] (W W₀ : WeierstrassCurve.Affine K) [W.IsElliptic]
  [Algebra K ℂ] [IsScalarTower K L ℂ]
  (reference : CurvePresentation W₀ L) (moving : CurvePresentation W L)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
  [LocallyOfFiniteType G.hom]

local notation "d₀" => reference.betti
local notation "d₁" => moving.betti
local notation "B" => moving.A.variety
local notation "B₀" => reference.A.variety
local notation "b₀" => reference.b
local notation "b₁" => moving.b

local notation "El" => Point (W.baseChange L)
local notation "BaseCoord" => moving.betti.basis
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))




open Q484.SingleCrystal Q484.Smooth Q484.Tensor Q484.Compression Q484.MovingCompare Q484.General Q484.Scales
set_option maxHeartbeats 2400000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
local instance entry76DyadicPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
open Q484.Criterion NumberField
open scoped TensorProduct
theorem entry76ReferenceDyadic [Finite (PairIndex I)] (n : ℤ) (hn : n ≠ 0)
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (skew : ∀ i j, E i j = -E j i) (unit : IsUnit E.det)
    (P : I → W.Point)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))

    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (hb₀ : letI := weierstrassAction W₀ L
           ∀ (g : L ≃ₐ[K] L) y, b₀ (g • y) = g • b₀ y)
    (hb₁ : letI := weierstrassAction W L
           ∀ (g : L ≃ₐ[K] L) y, b₁ (g • y) = g • b₁ y)
    (i : ∀ j, schemeTorus K Unit ⟶ S j) [∀ j, Mono (i j)] [∀ j, IsMonHom (i j)]
    (zero : ∀ j, i j ≫ f j = 1)
    (ex : ∀ j U (a : U ⟶ S j), a ≫ f j = 1 → ∃ b, b ≫ i j = a)
    {J : Type} [Fintype J]
    (emb : moving.A.variety.left ⟶ space J K) [IsClosedImmersion emb]
    (hemb : emb ≫ projection J K = moving.A.variety.hom)
    (sections : ∀ j (a : moving.A.variety.left), ∃ V : moving.A.variety.left.Opens, a ∈ V ∧
      ∃ s : openSource B V ⟶ S j, s ≫ f j = openArrow B V)
    (hgA : milneGoodModel moving.A) (hgB : milneGoodModel reference.A)
    (hetA : milneNormalization L moving.A) (hetB : milneNormalization L reference.A)
    (proj : ((fun k => b₁ (mapFieldPoints (u ≫ Pi.π (fun _ : I => B) k)
      (restrictPoints G (fieldPointArrow K L) R)))) =
      fun j => weierstrassBasePoint W L (P j))
    (e : ∀ l : Nat.Primes, killedBy l.val El →+ (killedBy l.val El →+ killedBy l.val (Additive Lˣ)))
    (alt : ∀ l v, e l v v = 0)
    (comparison : ∀ l : Nat.Primes, ∀ (x y : killedBy l.val El),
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
      (moving.betti.sameDetTate d₀ (moving.betti.weilDetOfPerfect d₀ pairings)).range.FiniteIndex)
    (H : AddSubgroup (I → El))
    (indep : LinearIndependent ℤ P)
    (multiple : ∃ m : ℕ, 0 < m ∧ m • (fun i => weierstrassBasePoint W L (P i)) ∈ H)
    (maps : AddSubgroup ((I → El) →+ El))
    (rowProj : ∀ i, detectorProjection i ∈ maps)
    (nonCM : ∀ f ∈ maps, ∀ i : I, ∃ n : ℤ, ∀ z : El, f (Pi.single i z) = n • z)
    (complement : H ≠ ⊤ → ∃ (D : AddSubgroup (I → El)) (n : ℕ)
      (u : (I → El) →+ (H × D)), 0 < n ∧
      (∀ (a : H) (b : D), u ((a : I → El) + (b : I → El)) = n • (a,b)) ∧
      ∀ i : I, ((detectorProjection i).comp H.subtype).comp
        ((AddMonoidHom.fst H D).comp u) ∈ maps)
    (relative : letI : TopologicalSpace El := ⊥
                ∃ V : Set (adelicTate I El), IsOpen V ∧
                  ((adelicKummerMap W L P (moving.tower P) (moving.start P) (moving.step P)).range : Set (adelicTate I El)) =
                    V ∩ {x | ∀ l n, x.val l n ∈ H})
    [IsAlgClosure K L]
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)

    {F T₀ : Type} [Field F] [CharZero F] [DecidableEq F] [NormedField T₀] [CharZero T₀] [Algebra F T₀]
    {M N : Type} [AddCommGroup M] [Module T₀ M] [AddCommGroup N] [Module T₀ N]
    (liftCurve : WeierstrassCurve F) [liftCurve.IsElliptic] (liftEnd : Module.End F (transportH1 liftCurve))
    (refBasis : Module.Basis (Fin 2) T₀ M) (s : Module.Basis (Fin 2) T₀ N)
    (cmp : M ≃ₗ[T₀] N) (refFrob : M →ₗ[T₀] M) (tgtFrob : N →ₗ[T₀] N)
    (A : Matrix (Fin 2) (Fin 2) F)
    (eq : A = traceGauge (-(liftCurve.b₂/12)) * transportCohomMatrix liftCurve liftCurve liftEnd * traceGauge (liftCurve.b₂/12))
    (refMap : transportH1 liftCurve →ₛₗ[algebraMap F T₀] M)
    (h₀ : refBasis 0 = refMap ((traceTransportBasis liftCurve.toAffine).equiv (1,0)))
    (h₁ : refBasis 1 = refMap ((traceTransportBasis liftCurve.toAffine).equiv (-(liftCurve.b₂/12),1)))
    (base : ∀ x, refFrob (refMap x) = refMap (liftEnd x)) (comm : ∀ x, tgtFrob (cmp x) = cmp (refFrob x))
    (cup : N →ₗ[T₀] N →ₗ[T₀] T₀) (cupAlt : ∀ x, cup x x = 0)
    (hs : cup (s 0) (s 1) = 1) (hr : cup (cmp (refBasis 0)) (cmp (refBasis 1)) = 1)
    (a : ℤ) (ha : a ≠ 0) (logs : I → Fin 2 → T₀) (heights : PairIndex I → T₀)
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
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
            actualWindowNodes W W₀ reference moving G E R f u v sq (WindowTorus.waveComult K) i zero ex U V mark k b word initial j q pool hdv ∧
            ∃ (D : ℕ) (cost : ℝ) (α β C D₀ : ℝ) (ef ep en nv cap : ℕ),
              0 < β ∧ 0 ≤ C ∧ β+C+3 < D₀ ∧ 0 < D ∧ 0 < α ∧ α < 1/(b:ℝ) ∧ ∀ᶠ r in atTop,
              prevBits b r (j r) ≤ (m r)^3 →
              ∀ v ∈ equationSpace ℂ (F r), ‖w - v‖ ≤ ((2:ℝ)^((m r / 2)^5))⁻¹ →
              ∀ h : ∀ i, anchor i < (m r)^D,
              ∃ (c : Node I (PairIndex I) ((m r)^D) → Cross I (PairIndex I) ℂ) (c₀ z : Cross I (PairIndex I) T₀),
                WindowDyadicRows prime place k ef ep en nv cap β C D₀ cost
                  (upperQ α (m r) (degree b r (j r)))
              p (scaledMarks (a : T₀) logs heights) (LinearMap.toMatrix refBasis s cmp.toLinearMap).transpose U (F r) (m r) (fun i => ⟨anchor i,h i⟩) c c₀ z) :
    Entry76Window A (LinearMap.toMatrix s s tgtFrob) := by
  refine entry76ReferenceWave W W₀ reference moving G n hn E skew unit P R f u v sq hb₀ hb₁
    i zero ex emb hemb sections hgA hgB hetA hetB proj e alt comparison weil D
    pairings image H indep multiple maps rowProj nonCM complement relative ball
    liftCurve liftEnd refBasis s cmp refFrob tgtFrob A eq refMap h₀ h₁
    base comm cup cupAlt hs hr a ha logs heights planes prime place U V mark hu hd ?_
  dsimp only
  intro p anchor ha hk hb j q pool ht hdeg sel he hw lower scale bounds instP instN hdv
  let res := data p anchor ha hk hb j q pool ht hdeg sel he hw lower scale bounds hdv
  refine ⟨res.1, ?_⟩
  apply Exists.imp _ res.2
  intro D
  intro h
  refine Exists.imp (fun cost h => ?_) h
  refine Exists.imp (fun α h => ?_) h
  refine Exists.imp (fun β h => ?_) h
  refine Exists.imp (fun C h => ?_) h
  refine Exists.imp (fun D₀ h => ?_) h
  refine Exists.imp (fun ef h => ?_) h
  refine Exists.imp (fun ep h => ?_) h
  refine Exists.imp (fun en h => ?_) h
  refine Exists.imp (fun nv h => ?_) h
  refine Exists.imp (fun cap h => ?_) h
  refine And.imp_right (fun h => ?_) h
  refine And.imp_right (fun h => ?_) h
  refine And.imp_right (fun h => ?_) h
  refine And.imp_right (fun h => ?_) h
  refine And.imp_right (fun h => ?_) h
  refine And.imp_right (fun h => ?_) h
  filter_upwards [h] with r hr
  intro bits v hv near bound
  refine Exists.imp (fun c hc => ?_) (hr bits v hv near bound)
  refine Exists.imp (fun c₀ hc => ?_) hc
  refine Exists.imp (fun z hz => ?_) hc
  exact WindowDyadicRows.toWave hz
#print axioms entry76ReferenceDyadic
end Q484.Katz
