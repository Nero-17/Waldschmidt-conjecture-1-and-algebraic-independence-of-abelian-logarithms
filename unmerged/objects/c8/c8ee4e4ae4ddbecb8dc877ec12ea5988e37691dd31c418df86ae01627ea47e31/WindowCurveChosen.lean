import Q484.SingleCrystal.WindowChosenArithmetic
import Q484.SingleCrystal.DifferentActual
import Q484.SingleCrystal.WindowPhysicalInput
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

local instance windowCurveChosenPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩


open Q484.SingleCrystal Q484.Smooth Q484.Tensor Q484.Compression Q484.MovingCompare Q484.General Q484.Scales
set_option maxHeartbeats 4100000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
theorem chosen_curve_window (k : ℕ) (n : ℤ) (hn : n ≠ 0)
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
    [IsAlgClosure K L]
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)
    {d : ℕ} (h' : Fin d ≃ Col I (PairIndex I))
    (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (mark : MarkIndex I (PairIndex I) → ℂ)
    (word : Fin k → Col I (PairIndex I))
    (initial : Set ((Fin k → Col I (PairIndex I)) → ℤ))
    (b : ℕ) (j q : ℕ → ℕ)
    (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (y : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (lower : ∀ᶠ t in atTop, ∀ p ∈ pool t, y t ≤ p)
    (cross : Cross I (PairIndex I) ℂ)
    (C₀ z : ℝ) (dMin exponent cc : ℕ)
    (hd₀ : 2 ≤ dMin) (hde : dMin ≤ exponent+135) (he : 3*(10*z)+4 ≤ ((exponent+135:ℕ):ℝ)) (hz : 2*((k:ℝ)+65) ≤ z) (hz' : ((dMin+10:ℕ):ℝ) ≤ 10*z) :
    let a := 1/(b:ℝ)
    let x := tensorPower k (rawFrame U V mark)
    let F := fun r => stageSystem x initial (d^k) (level b (d^k)) (cutoff b) r (j r)
    let N := fun r => (Q484.Main.sampledIndex (F r) (pool r) (q r))^k
    let W' := fun r (l : ↥(pool r)) => reducedEquationLattice l.val (F r)
    ∀ [∀ t, NeZero (N t)] (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ N t),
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
      ∃ (Q' : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
        (hQ' : ∀ t, N t • Q' t = restrictPoints G (fieldPointArrow K (M t)) R)
        (c' : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)),
      (let π := fun j => moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
       let φ := (schemeFibreEquiv (L := L) f u v sq).trans
         (fibreChange b₁ (fun j => mapFieldPoints (L := L) (f j)))
       BettiMatch W W₀ d₀ d₁ G B B₀ (fun t => ↥(M t)) N b₀ b₁
         (realizedInjection π (fun j => curveTorusInjection L (curve_torus_multiplication K comult) (i j)) (fun j => curve_torus_exact (curve_torus_multiplication K comult) (i j) (f j) (zero j) (ex j) b₁) φ) (realizedProjection π φ)) β₀ β c' ∧
      ∀ (C : ∀ r, ∀ l : ↥(pool r), Submodule (ZMod l.val) ((Fin k → Col I (PairIndex I)) → ZMod l.val))
        (h : ∀ r, ∀ l : ↥(pool r), IsCompl (W' r l) (C r l)), ∀ᶠ r in atTop,
        ∀ [Nonempty (Fin ⌈X (Q484.Main.sampledIndex (F r) (pool r) (q r))^3⌉₊)] (haux : q r ∣ N r)
          (z : ∀ l : ↥(pool r), C r l →ₗ[ZMod l.val] W' r l),
          let σ := wordRepresentation k (columnProduct (columnLinear (N r) _ (Q' r) (hQ' r)
            (fun g : M r ≃ₐ[K] M r => smul_extendPoints g R) (c' r)) (doublePure (N r) (β₀ r) (β r)))
          let m := Q484.Main.sampledIndex (F r) (pool r) (q r)
          let event := fun g : M r ≃ₐ[K] M r =>
            complementEvent (W' r) (C r) (h r) (fun l => reduceRepresentation (hd r l) σ)
              (Q484.Scales.count b r (j r)) g z
          Nonempty (ActualColumnImage I k (-E 0 1) (pool r) (hd r) σ) →
          (badSet event).Nonempty →
          0 < Q484.Scales.count b r (j r) ∧
          0 < window b r (j r) ∧ (∀ l ∈ pool r, window b r (j r) ≤ l) ∧
          WindowLetters h' U V mark cross a C₀ dMin exponent cc m (degree b r (j r))
            (samplingSubgroup word (pool r) haux (hd r) (fun l => pulledGraph (h r l) (z l))) σ event)) →
    WindowPhysicalInput K (-E 0 1) h' U V mark word initial b j q pool hd := by
  intro a x F N W' inst hd nodes Result mk
  have tower :=
    window_chosen_arithmetic W W₀ reference moving G k n hn E skew unit P R f u v sq hb₀ hb₁
      comult i zero ex emb hemb sections hgA hgB hetA hetB proj e alt comparison weil D
      pairings image H indep multiple maps rowProj nonCM complement relative N pool y hy lower hd
  refine tower.elim fun M spec => ?_
  have hM := spec.1
  have nM := spec.2.1

  have rest := spec.2.2.2.2
  have actual := rest.2.2
  refine rest.1.elim fun Q hQ => ?_
  letI : ∀ t, FiniteDimensional K (M t) := hM
  letI : ∀ t, Normal K (M t) := nM
  letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
  letI : ∀ t, IsScalarTower ℚ K (M t) := fun t => by infer_instance
  letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
  letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
  have cost := @spec.2.2.2.1
  have fixing := (actual Q hQ).1
  obtain ⟨β₀, β, c, matched, _⟩ := (actual Q hQ).2.1
  obtain ⟨Q', hQ', c', matched', ready⟩ := nodes M hM nM Q hQ fixing β₀ β c matched
  have good := (actual Q' hQ').2.2 β₀ β c' matched'
  refine mk (L := L) cross C₀ z dMin exponent cc hd₀ hde he hz hz'
    (Fintype.card (Col I (PairIndex I)) ^ 2 + Fintype.card (Col I (PairIndex I)) + 1 + 7 + 7)
    M hM nM G B B₀ R ?_ (fun t => ball (M t)) Q' hQ'
      (fun a b d => a = β₀ ∧ b = β ∧ d = c')
      ⟨β₀, β, c', ⟨rfl, rfl, rfl⟩, good⟩ ?_
  · exact fun m d hm hN => cost m d hm hN (fun t T => orbit_different_bound K (M t) T)
  · intro a' b' d' eqs
    rcases eqs with ⟨rfl,rfl,rfl⟩
    exact ready

#print axioms chosen_curve_window
end Q484.JointCrystal







