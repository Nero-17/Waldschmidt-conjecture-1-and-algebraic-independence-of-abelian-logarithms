import Q484.SingleCrystal.ChainDoubleTower
import Q484.SingleCrystal.ChainRootLayer
import Q484.SingleCrystal.ChainChosenChart
import Q484.SingleCrystal.ChainChosenTower
import Q484.SingleCrystal.ChainWindowTowerChart
import Q484.SingleCrystal.CurveTowerFixed
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Division
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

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
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Q484.Criterion NumberField
open scoped TensorProduct
open Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Arch Q484.Local Q484.HeightFull Q484.AddChange
open scoped NumberField Classical Matrix
attribute [local instance] modeLabelsFintype
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
local instance chainChosenRootsPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩

theorem chainChosenRoots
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
    [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]
    (comult :
      schemeTorusPoints K (torusRing K Bool) Unit
          (fun _ => curveUniversalUnits K true * curveUniversalUnits K false) =
      schemeTorusPoints K (torusRing K Bool) Unit (fun _ => curveUniversalUnits K true) *
      schemeTorusPoints K (torusRing K Bool) Unit (fun _ => curveUniversalUnits K false))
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
      (weierstrassKernel_base W L l.val (P j.val.2)) (curveTorusInjection L (curve_torus_multiplication K comult) (i j)) (moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))) (e l))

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
    {Aπ : Type*} [AddCommGroup Aπ] (Dchart : WindowTowerChart Aπ I)
    (βbase : I → Fin 2 → ℂ) (γ₀ : PairIndex I → ℂ)
    (g₂ : I ⊕ (Bool × Fin 2) → K) (Y : ∀ i, (Labels (upperMarks (I := I))) i → K) (imag : K)
    (ball : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (ℓ : ℕ) [Fact ℓ.Prime] [(Ideal.span {(ℓ : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(ℓ : ℤ)})]
    (Csample ε : ℝ) (hsample : 0 ≤ Csample) (hε : 0 < ε) (pole recvCount awayCount : ℕ)
    (k b : ℕ) (word : FrameWord I (PairIndex I) k)
    (initial : Set ((Fin k → Col I (PairIndex I)) → ℤ))
    (j q : ℕ → ℕ) (pool : ℕ → Finset ℕ) [∀ r, ∀ t : ↥(pool r), Fact t.val.Prime]
    (hk : 2 ≤ k) (hb : 0 < b) (hd : 0 < Fintype.card (Col I (PairIndex I))) :
  let U := Dchart.Ω₀.adjugate
  let V := manyNodeSplitB Dchart.Ω₀ Dchart.Ω₁
  let mark := manyNodeFrameMark βbase γ₀
  let d := (Fintype.card (Col I (PairIndex I)))^k
  let w := tensorPower k (rawFrame U V mark)
  let F := fun r => stageSystem w initial d (level b d) (cutoff b) r (j r)
  let N := fun r => (Q484.Main.sampledIndex (F r) (pool r) (q r))^k
  ∀ [inst : ∀ r, NeZero (N r)] (hdv : ∀ r, ∀ t : ↥(pool r), t.val ∣ N r),
  (∀ᶠ r in atTop, DenseSelectedAt word w initial k ℓ b d r (j r) (q r) (pool r)) →
  Tendsto (fun r => window b r (j r)) atTop atTop →
  (∀ᶠ r in atTop, ∀ l ∈ pool r, window b r (j r) ≤ l) →
  let m := fun r => Q484.Main.sampledIndex (F r) (pool r) (q r)
  (∀ (M : ℕ → IntermediateField K L)
                  (hM : ∀ t, FiniteDimensional K (M t)) (hn : ∀ t, Normal K (M t)),
              letI : ∀ t, FiniteDimensional K (M t) := hM
              letI : ∀ t, Normal K (M t) := hn
              letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
              letI : ∀ t, IsScalarTower ℚ K (M t) := fun t => by infer_instance
              letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
              letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
              ∀ (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
                  (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R),
                  (∀ t, (M t).fixingSubgroup = divStabilizer K L (N t) (towerPoints K (M t) L G (Q t)) ⊓
                    divStabilizer K L (N t) (0 : fieldRows B₀ L) ⊓ divStabilizer K L (N t) (0 : fieldRows B L)) →
                (∀ (β₀ : ∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
                   (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
                   (c : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)),
                (let π := fun j => moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
                 let φ := (schemeFibreEquiv (L := L) f u v sq).trans
                   (fibreChange b₁ (fun j => mapFieldPoints (L := L) (f j)))
                 BettiMatch W W₀ d₀ d₁ G B B₀ (fun t => ↥(M t)) N b₀ b₁
                   (realizedInjection π (fun j => curveTorusInjection L (curve_torus_multiplication K comult) (i j)) (fun j => curve_torus_exact (curve_torus_multiplication K comult) (i j) (f j) (zero j) (ex j) b₁) φ) (realizedProjection π φ)) β₀ β c →
                ∀ᶠ r in atTop, ChainRootLayer (N r) (β r) (c r)
                    (restrictPoints G (fieldPointArrow K (M r)) R) (Q r)
                    (fun x hdiv basis => ∀ q' : ℕ, 0 < q' →
                    Fintype.card (CurveBoxBlock I)*pole*q' ≤ N r ^ 2 →
                    Fintype.card (CurveBoxBlock I)*recvCount*q' ≤ N r ^ 2 →
                    2*q'*Fintype.card I ≤ ⌊((N r):ℝ)^ε⌋₊ → 2*q' ≤ ⌊((N r):ℝ)^ε⌋₊ →
                    ∃ Wref Wmov : WeierstrassCurve.Affine K,
                    ChainNodeReal (Fintype.equivFin (Col I (PairIndex I))) Dchart.chart Dchart.Ω₀ Dchart.Ω₁ βbase γ₀ Dchart.periods g₂ Y imag
                      (restrictPoints G (fieldPointArrow K (M r)) R) x hdiv basis (β₀ r) (β r) Wref Wmov
                      (IsScalarTower.toAlgHom ℚ (M r) ℂ) q' awayCount (smoothR (m r)) Csample (receivingPlaces (M r) place)))) →
  chosenWindowNodes W W₀ reference moving G E R f u v sq comult i zero ex U V mark k b word initial j q pool hdv := by
  intro U V mark d w F N inst hdv hs hy lower m geometry
  refine chainChosenChart W W₀ reference moving G E skew unit P R f u v sq hb₀ hb₁ comult i zero ex
    emb hemb sections hgA hgB hetA hetB proj e alt comparison weil D pairings image H indep multiple maps
    rowProj nonCM complement relative Dchart βbase γ₀
    g₂ Y imag ball ℓ place Csample ε hsample hε pole recvCount awayCount k b word initial j q pool hk hb hd hdv hs hy lower ?_
  intro M hM hn
  letI : ∀ t, FiniteDimensional K (M t) := hM
  letI : ∀ t, Normal K (M t) := hn
  letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
  letI : ∀ t, IsScalarTower ℚ K (M t) := fun t => by infer_instance
  letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
  letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
  dsimp only
  intro Q hQ fixing β₀ β c matchB
  let pr := fun j => moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
  let eqv := (schemeFibreEquiv (L := L) f u v sq).trans
    (fibreChange b₁ (fun j => mapFieldPoints (L := L) (f j)))
  let inc := fun j => curveTorusInjection L (curve_torus_multiplication K comult) (i j)
  have hx := fun j => curve_torus_exact (curve_torus_multiplication K comult) (i j) (f j) (zero j) (ex j) b₁
  have hz : ∀ y, realizedProjection pr eqv (realizedInjection pr inc hx eqv y) = 0 := by
    intro y
    change fibreProjection pr (eqv (eqv.symm (fibreInjection pr inc hx y))) = 0
    rw [eqv.apply_symm_apply, fibre_exact pr inc hx]
    exact ⟨y,rfl⟩
  refine chainDoubleTower W W₀ d₀ d₁ G B B₀ (fun t => ↥(M t)) N b₀ b₁
    (realizedInjection pr inc hx eqv) (realizedProjection pr eqv) β₀ β c matchB hz
    (fun r => restrictPoints G (fieldPointArrow K (M r)) R) Q hQ
    (fun r x hdiv basis => ∀ q' : ℕ, 0 < q' →
                    Fintype.card (CurveBoxBlock I)*pole*q' ≤ N r ^ 2 →
                    Fintype.card (CurveBoxBlock I)*recvCount*q' ≤ N r ^ 2 →
                    2*q'*Fintype.card I ≤ ⌊((N r):ℝ)^ε⌋₊ → 2*q' ≤ ⌊((N r):ℝ)^ε⌋₊ →
                    ∃ Wref Wmov : WeierstrassCurve.Affine K,
                    ChainNodeReal (Fintype.equivFin (Col I (PairIndex I))) Dchart.chart Dchart.Ω₀ Dchart.Ω₁ βbase γ₀ Dchart.periods g₂ Y imag
                      (restrictPoints G (fieldPointArrow K (M r)) R) x hdiv basis (β₀ r) (β r) Wref Wmov
                      (IsScalarTower.toAlgHom ℚ (M r) ℂ) q' awayCount (smoothR (m r)) Csample (receivingPlaces (M r) place)) ?_
  filter_upwards [geometry M hM hn Q hQ fixing β₀ β c matchB] with r hr
  exact chainRootChoose _ _ _ _ _ _ (hQ r) hr

#print axioms chainChosenRoots
end Q484.JointCrystal
