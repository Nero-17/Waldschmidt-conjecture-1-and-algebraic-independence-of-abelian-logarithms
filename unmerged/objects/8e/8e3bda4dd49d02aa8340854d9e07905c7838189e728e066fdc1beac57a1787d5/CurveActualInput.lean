import Q484.SingleCrystal.WindowIndependent
import Q484.SingleCrystal.WindowCurveCount
import Q484.SingleCrystal.CurvePhysicalInput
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
set_option pp.rawOnError true
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
local instance actualWindowPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
open Q484.Criterion NumberField
open scoped TensorProduct
def actualWindowNodes
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))

    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]
    (comult :
      schemeTorusPoints K (torusRing K Bool) Unit
          (fun _ => curveUniversalUnits K true * curveUniversalUnits K false) =
      schemeTorusPoints K (torusRing K Bool) Unit (fun _ => curveUniversalUnits K true) *
      schemeTorusPoints K (torusRing K Bool) Unit (fun _ => curveUniversalUnits K false))
    (i : ∀ j, schemeTorus K Unit ⟶ S j) [∀ j, Mono (i j)] [∀ j, IsMonHom (i j)]
    (zero : ∀ j, i j ≫ f j = 1)
    (ex : ∀ j U (a : U ⟶ S j), a ≫ f j = 1 → ∃ b, b ≫ i j = a)
    (U V : Matrix (Fin 2) (Fin 2) ℂ) (mark : MarkIndex I (PairIndex I) → ℂ)
    (k b : ℕ) (word : FrameWord I (PairIndex I) k)
    (initial : Set ((Fin k → Col I (PairIndex I)) → ℤ))
    (j q : ℕ → ℕ) (pool : ℕ → Finset ℕ) [∀ r, ∀ t : ↥(pool r), Fact t.val.Prime] :=
  let d := (Fintype.card (Col I (PairIndex I)))^k
  let w := tensorPower k (rawFrame U V mark)
  let F := fun r => stageSystem w initial d (level b d) (cutoff b) r (j r)
  let N := fun r => (Q484.Main.sampledIndex (F r) (pool r) (q r))^k
  fun [inst : ∀ r, NeZero (N r)] (hdv : ∀ r, ∀ t : ↥(pool r), t.val ∣ N r) =>
  ∃ (cross : Cross I (PairIndex I) ℂ) (C₀ z : ℝ) (dMin exponent cc : ℕ),
              2 ≤ dMin ∧ dMin ≤ exponent+135 ∧ 3*(10*z)+4 ≤ ((exponent+135:ℕ):ℝ) ∧
              2*((k:ℝ)+65) ≤ z ∧ ((dMin+10:ℕ):ℝ) ≤ 10*z ∧
              let W' := fun r (l : ↥(pool r)) => reducedEquationLattice l.val (F r)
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
                ∀ (C : ∀ r, ∀ l : ↥(pool r), Submodule (ZMod l.val) ((Fin k → Col I (PairIndex I)) → ZMod l.val))
                  (h : ∀ r, ∀ l : ↥(pool r), IsCompl (W' r l) (C r l)), ∀ᶠ r in atTop,
                  ∀ [Nonempty (Fin ⌈X (Q484.Main.sampledIndex (F r) (pool r) (q r))^3⌉₊)] (haux : q r ∣ N r)
                    (z : ∀ l : ↥(pool r), C r l →ₗ[ZMod l.val] W' r l),
                    let σ := wordRepresentation k (columnProduct (columnLinear (N r) _ (Q r) (hQ r)
                      (fun g : M r ≃ₐ[K] M r => smul_extendPoints g R) (c r)) (doublePure (N r) (β₀ r) (β r)))
                    let m := Q484.Main.sampledIndex (F r) (pool r) (q r)
                    let event := fun g : M r ≃ₐ[K] M r =>
                      complementEvent (W' r) (C r) (h r) (fun l => reduceRepresentation (hdv r l) σ)
                        (Q484.Scales.count b r (j r)) g z
                    Nonempty (ActualColumnImage I k (-E 0 1) (pool r) (hdv r) σ) →
                    (badSet event).Nonempty →
                    WindowLetters (Fintype.equivFin (Col I (PairIndex I))).symm U V mark cross (1/(b:ℝ)) C₀ dMin exponent cc m (degree b r (j r))
                      (samplingSubgroup word (pool r) haux (hdv r) (fun l => pulledGraph (h r l) (z l))) σ event))

theorem actual_curve_physical (n : ℤ) (hn : n ≠ 0)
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
    (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
    (Wint : WeierstrassCurve.Affine ℤ) (eW : BernardiRationalPoints Wint ≃+ Wq.Point)
    (toK : BernardiRationalPoints Wint →+ W.Point) (hK : Function.Injective toK)
    (idx : I ≃ Fin (Module.finrank ℚ (ℚ ⊗[ℤ] Wq.Point)))
    (mult : ℕ) (hmult : 0 < mult)
    (hP : P = fun i => mult • toK (Q484.Signed.windowBernardiLift Wq eW (idx i)))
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

    {T₀ : Type} [Field T₀] [CharZero T₀]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (mp : MarkIndex I (PairIndex I) → T₀) (Bcr : Matrix (Fin 2) (Fin 2) T₀)
    (U V : Matrix (Fin 2) (Fin 2) ℂ) (mark : MarkIndex I (PairIndex I) → ℂ)
    (data :
      let x := rawFrame U V mark
      ∀ (p : MvPolynomial (MarkIndex I (PairIndex I) ⊕ (Fin 2 × Fin 2)) ℚ)
        (anchor : MarkIndex I (PairIndex I) ⊕ Fin 5 → ℕ), anchorValue p anchor ≠ 0 →
        let k := 2 * degreeBound p
        let d := (Fintype.card (Col I (PairIndex I)))^k
        let w := tensorPower k x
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
            actualWindowNodes W W₀ reference moving G E R f u v sq comult i zero ex U V mark k b word initial j q pool hdv ∧
            ∃ (D : ℕ) (cost : ℝ) (α β C D₀ : ℝ) (ef ep en nv cap : ℕ),
              0 < β ∧ 0 ≤ C ∧ β+C+3 < D₀ ∧ 0 < D ∧ 0 < α ∧ α < 1/(b:ℝ) ∧ ∀ᶠ r in atTop,
              prevBits b r (j r) ≤ (m r)^3 →
              ∀ v ∈ equationSpace ℂ (F r), ‖w - v‖ ≤ ((2:ℝ)^((m r / 2)^5))⁻¹ →
              ∀ h : ∀ i, anchor i < (m r)^D,
              ∃ (c : Node I (PairIndex I) ((m r)^D) → Cross I (PairIndex I) ℂ) (c₀ z : Cross I (PairIndex I) T₀),
                WindowModelRows prime place (auxU k (m r)) ef ep en nv cap β C D₀ ((m r:ℝ) * smoothR (m r)^cost)
                  (upperQ α (m r) (degree b r (j r)))
              (precision ((1/(b:ℝ)+α)/2) (m r) (degree b r (j r)) / 3) p mp Bcr U (F r) (m r) (fun i => ⟨anchor i,h i⟩) c c₀ z) :
    CurvePhysicalInput prime place (-E 0 1) mp Bcr U V mark := by
  run_tac
    let ctx ← Lean.getLCtx
    for decl in ctx do
      for fv in (Lean.collectFVars {} decl.type).fvarIds do
        if !ctx.contains fv then
          let app := decl.type.find? fun a => a.isApp && a.getAppArgs.contains (.fvar fv)
          if let some a := app then
            Lean.logError m!"foreign {decl.userName} {fv.name} {a.getAppFn} {a.getAppNumArgs}"
  dsimp only [CurvePhysicalInput] at *
  intro p anchor ha hk hb j q pool ht hdeg sel he hw lower scale bounds instP instN hdv
  let res := data p anchor ha hk hb j q pool ht hdeg sel he hw lower scale bounds hdv
  refine ⟨?_,res.2⟩

  refine res.1.elim fun cross h => h.elim fun C₀ h => h.elim fun z h => h.elim fun dMin h => h.elim fun exponent h => h.elim fun cc h => ?_
  have hd₀ := h.1
  have hde := h.2.1
  have he' := h.2.2.1
  have hz := h.2.2.2.1
  have hz' := h.2.2.2.2.1
  have nodes := h.2.2.2.2.2
  have indep : LinearIndependent ℤ P := by
    rw [hP]
    exact (Q484.Signed.windowBernardiIndependent Wq eW toK hK mult hmult).comp idx idx.injective
  exact actual_curve_window_count W W₀ reference moving G (2 * degreeBound p) n hn E skew unit P R f u v sq hb₀ hb₁
    comult i zero ex emb hemb sections hgA hgB hetA hetB proj e alt comparison weil D
    pairings image H indep multiple maps rowProj nonCM complement relative ball
    (Fintype.equivFin (Col I (PairIndex I))).symm U V mark _ _ _ j q pool
    hb sel lower cross C₀ z dMin exponent cc hd₀ hde he' hz hz' hdv nodes

#print axioms actual_curve_physical
end Q484.JointCrystal




