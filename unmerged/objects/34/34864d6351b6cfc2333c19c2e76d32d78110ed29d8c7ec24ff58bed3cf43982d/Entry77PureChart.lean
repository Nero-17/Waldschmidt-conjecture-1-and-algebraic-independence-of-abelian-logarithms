import Q484.Katz.Entry77PureChosen
import Q484.Katz.Entry77LetterStream
import Q484.Katz.Entry76Empty
import Q484.SingleCrystal.ChainChosenChart
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Katz
open Q484.JointCrystal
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
local instance entry77PureChartPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
open Q484.Criterion NumberField
open scoped TensorProduct
attribute [local instance] WindowTorus.group WindowTorus.comm

variable {L : Type} [Field L] [CharZero L] [DecidableEq L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L]
    {T₀ : Type} [Field T₀] [CharZero T₀]
    {prime : ℕ} [Fact prime.Prime]

attribute [local instance] Entry77EmptyPullback.group Entry77EmptyPullback.comm
  Entry77EmptyPullback.finiteType Entry77EmptyPullback.sGroup Entry77EmptyPullback.sComm
  Entry77EmptyPullback.fMon Entry77EmptyPullback.uMon Entry77EmptyPullback.vMon
  Entry77EmptyPullback.iMono Entry77EmptyPullback.iMon

open Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Arch Q484.Local Q484.HeightFull Q484.AddChange
open scoped NumberField Classical Matrix
attribute [local instance] modeLabelsFintype
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency true
def Entry77ChartGeometry
    {I K : Type} [IsEmpty I] [LinearOrder I] [Fintype I]
    [Field K] [NumberField K] [Algebra K L] [IsGalois K L] [Algebra L ℂ]
    [DecidableEq K] (W W₀ : WeierstrassCurve.Affine K) [W.IsElliptic]
    [Algebra K ℂ] [IsScalarTower K L ℂ]
    (reference : CurvePresentation W₀ L) (moving : CurvePresentation W L)
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    [Finite (PairIndex I)] [IsAlgClosure K L]
    (place : Ideal (𝓞 K)) [place.IsMaximal]
    {Aπ : Type*} [AddCommGroup Aπ] (Dchart : WindowTowerChart Aπ I)
    (g₂ : I ⊕ (Bool × Fin 2) → K) (Y : ∀ i, (Labels (upperMarks (I := I))) i → K) (imag : K)
    (Csample ε : ℝ) (pole recvCount awayCount : ℕ)
    (m N : ℕ → ℕ) [∀ r, NeZero (N r)] : Prop :=
  let h := entry77EmptyPullback I moving.A.variety
  (∀ (M : ℕ → IntermediateField K L)
                  (hM : ∀ t, FiniteDimensional K (M t)) (hn : ∀ t, Normal K (M t)),
              letI : ∀ t, FiniteDimensional K (M t) := hM
              letI : ∀ t, Normal K (M t) := hn
              letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
              letI : ∀ t, IsScalarTower ℚ K (M t) := fun t => by infer_instance
              letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
              letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
              ∀ (Q : ∀ t, schemePoints h.G (Over.mk (fieldSpecMap K (M t))))
                  (hQ : ∀ t, N t • Q t = restrictPoints h.G (fieldPointArrow K (M t)) 0),
                  (∀ t, (M t).fixingSubgroup = divStabilizer K L (N t) (towerPoints K (M t) L h.G (Q t)) ⊓
                    divStabilizer K L (N t) (0 : fieldRows reference.A.variety L) ⊓ divStabilizer K L (N t) (0 : fieldRows moving.A.variety L)) →
                (∀ (β₀ : ∀ t, killedBy (N t) (schemePoints reference.A.variety (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
                   (β : ∀ t, killedBy (N t) (schemePoints moving.A.variety (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
                   (c : ∀ t, killedBy (N t) (schemePoints h.G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)),
                (let π := fun j => moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (h.f j))
                 let φ := (schemeFibreEquiv (L := L) h.f h.u h.v h.sq).trans
                   (fibreChange moving.b (fun j => mapFieldPoints (L := L) (h.f j)))
                 BettiMatch W W₀ reference.betti moving.betti h.G moving.A.variety reference.A.variety (fun t => ↥(M t)) N reference.b moving.b
                   (realizedInjection π (fun j => curveTorusInjection L (curve_torus_multiplication K (WindowTorus.waveComult K)) (h.i j)) (fun j => curve_torus_exact (curve_torus_multiplication K (WindowTorus.waveComult K)) (h.i j) (h.f j) (isEmptyElim j.val.1) (isEmptyElim j.val.1) moving.b) φ) (realizedProjection π φ)) β₀ β c →
                ∀ᶠ r in atTop, ∀ q' : ℕ, 0 < q' →
                    Fintype.card (CurveBoxBlock I)*pole*q' ≤ N r ^ 2 →
                    Fintype.card (CurveBoxBlock I)*recvCount*q' ≤ N r ^ 2 →
                    2*q'*Fintype.card I ≤ ⌊((N r):ℝ)^ε⌋₊ → 2*q' ≤ ⌊((N r):ℝ)^ε⌋₊ →
                    ∃ Wref Wmov : WeierstrassCurve.Affine K,
                    ChainNodeReal (Fintype.equivFin (Col I (PairIndex I))) Dchart.chart Dchart.Ω₀ Dchart.Ω₁ 0 0 Dchart.periods g₂ Y imag
                      (restrictPoints h.G (fieldPointArrow K (M r)) 0) (Q r) (hQ r) (c r) (β₀ r) (β r) Wref Wmov
                      (IsScalarTower.toAlgHom ℚ (M r) ℂ) q' awayCount (smoothR (m r)) Csample (receivingPlaces (M r) place)))

theorem Entry77Pure.chart
    (Bp : Matrix (Fin 2) (Fin 2) T₀) (hBp : Bp.det = 1)
        {I K : Type} [IsEmpty I] [LinearOrder I] [Fintype I]
      [Field K] [NumberField K]  [Algebra K L] [IsGalois K L]
       [Algebra L ℂ]
       [DecidableEq K] (W W₀ : WeierstrassCurve.Affine K) [W.IsElliptic]
      [Algebra K ℂ] [IsScalarTower K L ℂ]
      (reference : CurvePresentation W₀ L) (moving : CurvePresentation W L)
      [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    [Finite (PairIndex I)]
        (E : Matrix (Fin 2) (Fin 2) ℤ)
        (skew : ∀ i j, E i j = -E j i) (unit : IsUnit E.det)
        (hb₀ : letI := weierstrassAction W₀ L
               ∀ (g : L ≃ₐ[K] L) y, reference.b (g • y) = g • reference.b y)
        (hb₁ : letI := weierstrassAction W L
               ∀ (g : L ≃ₐ[K] L) y, moving.b (g • y) = g • moving.b y)
        {J : Type} [Fintype J]
        (emb : moving.A.variety.left ⟶ space J K) [IsClosedImmersion emb]
        (hemb : emb ≫ projection J K = moving.A.variety.hom)
        (hgA : milneGoodModel moving.A) (hgB : milneGoodModel reference.A)
        (hetA : milneNormalization L moving.A) (hetB : milneNormalization L reference.A)
        (e : ∀ l : Nat.Primes, killedBy l.val (Point (W.baseChange L)) →+ (killedBy l.val (Point (W.baseChange L)) →+ killedBy l.val (Additive Lˣ)))
        (alt : ∀ l v, e l v v = 0)
        (comparison : ∀ l : Nat.Primes, ∀ (x y : killedBy l.val (Point (W.baseChange L))),
          x.val = (periodTower W L moving.betti.exp moving.betti.Λ moving.betti.hexp moving.betti.hinj moving.betti.exactness moving.betti.ha).val l 0 0 →
          y.val = (periodTower W L moving.betti.exp moving.betti.Λ moving.betti.hexp moving.betti.hinj moving.betti.exactness moving.betti.ha).val l 0 1 →
          algebraMap L ℂ (((e l x y).val.toMul) : L) =
            Complex.exp (2 * Real.pi * Complex.I * ((-E 0 1 : ℤ) : ℂ) / l.val))
        (weil : ∀ l : Nat.Primes, ∀ (g : (weierstrassKernel W L l.val)) v w, torsionTranslate l.val g (e l v w) =
          e l (torsionTranslate l.val g v) (torsionTranslate l.val g w))
        (pairings : ∀ (p : Nat.Primes) (n : ℕ), PerfectWeil W L (p.val^n) ∧ PerfectWeil W₀ L (p.val^n))
        (image : (moving.betti.tate.range.FiniteIndex ∧
          ∃ A : ∀ p : Nat.Primes, Mat2 ℚ_[p.val],
            (∀ (p : Nat.Primes) (t : ℚ_[p.val]), A p ≠ t • (1 : Mat2 ℚ_[p.val])) ∧
            ∀ p g, A p * (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (reference.betti.tate g p).val =
              (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (reference.betti.tate g p).val * A p) ∨
          (moving.betti.sameDetTate reference.betti (moving.betti.weilDetOfPerfect reference.betti pairings)).range.FiniteIndex)
        [IsAlgClosure K L]
        (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)

        {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
         (place : Ideal (𝓞 K)) [place.IsMaximal]
        [place.LiesOver (Ideal.span {(prime : ℤ)})]
        [(Ideal.span {(prime : ℤ)}).IsMaximal]
        {Aπ : Type*} [AddCommGroup Aπ] (Dchart : WindowTowerChart Aπ I)
        (g₂ : I ⊕ (Bool × Fin 2) → K) (Y : ∀ i, (Labels (upperMarks (I := I))) i → K) (imag : K)
        (Csample ε : ℝ) (hsample : 0 ≤ Csample) (hε : 0 < ε) (pole recvCount awayCount : ℕ)
        (hu : Dchart.Ω₀.adjugate.det ≠ 0) (hd : (manyNodeSplitB Dchart.Ω₀ Dchart.Ω₁).det = 1)
        (data :
          ∀ (p : MvPolynomial (MarkIndex I (PairIndex I) ⊕ (Fin 2 × Fin 2)) ℚ)
            (anchor : MarkIndex I (PairIndex I) ⊕ Fin 5 → ℕ), anchorValue p anchor ≠ 0 →
            let k := 2 * degreeBound p
            let d := (Fintype.card (Col I (PairIndex I)))^k
            let w := tensorPower k (rawFrame Dchart.Ω₀.adjugate (manyNodeSplitB Dchart.Ω₀ Dchart.Ω₁) (0 : MarkIndex I (PairIndex I) → ℂ))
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
                Entry77ChartGeometry W W₀ reference moving place Dchart g₂ Y imag Csample ε pole recvCount awayCount m N ∧
                ∃ (D : ℕ) (cost : ℝ) (α β C D₀ : ℝ) (ef ep en nv cap : ℕ),
                  0 < β ∧ 0 ≤ C ∧ β+C+3 < D₀ ∧ 0 < D ∧ 0 < α ∧ α < 1/(b:ℝ) ∧ ∀ᶠ r in atTop,
                  prevBits b r (j r) ≤ (m r)^3 →
                  ∀ v ∈ equationSpace ℂ (F r), ‖w - v‖ ≤ ((2:ℝ)^((m r / 2)^5))⁻¹ →
                  ∀ h : ∀ i, anchor i < (m r)^D,
                  let y := fun i => (⟨anchor i,h i⟩ : Fin ((m r)^D))
                  let sub := equationSpace ℂ (F r)
                  let form := frameForm (coeff p)
                  let jet := transformedSample (fun _ => 1) (gridValue p) (gridVector k Dchart.Ω₀.adjugate) y
                  sub ⊓ LinearMap.ker form.toLinearMap < sub →
                  ∀ a : (Fin 5 → Fin ((m r)^D)) → FrameTensor I (PairIndex I) k,
                  (∀ i, a i ∈ sub) → (∀ i, form (a i) = 0) →
                  (∀ i, ‖jet (entry77Node I _ i) - a i‖ ≤ ((2:ℝ)^((m r)^4))⁻¹) →
                  Entry77LetterStream prime place k ef ep en nv cap β C D₀ cost
                    (upperQ α (m r) (degree b r (j r))) (m r)
                    (receivingJet p 0 Bp 0 0 y =
                      Q484.Readout.pureCoordinates k (Q484.JointCrystal.jetDirection I (PairIndex I) T₀))) :
      Entry77Pure L prime Bp := by
  refine Entry77Pure.chosen Bp hBp (I := I) W W₀ reference moving E skew unit
    hb₀ hb₁ emb hemb hgA hgB hetA hetB e alt comparison weil pairings image ball planes place
    Dchart.Ω₀.adjugate (manyNodeSplitB Dchart.Ω₀ Dchart.Ω₁) hu hd ?_
  dsimp only
  intro p anchor nz hk hb j q pool ht hdeg sel he hw lower scale bounds instP instN hdv
  have res := data p anchor nz hk hb j q pool ht hdeg sel he hw lower scale bounds hdv
  refine ⟨?_,?_⟩
  swap
  · obtain ⟨D,cost,α,β,C,D₀,ef,ep,en,nv,cap,hβ,hC,hD₀,hD,hα,hlt,hrows⟩ := res.2
    refine ⟨D,cost,α,β,C,D₀,ef,ep,en,nv,cap,hβ,hC,hD₀,hD,hα,hlt,?_⟩
    filter_upwards [hrows, entry77ConditionalStream prime place _ ef ep en nv cap β C D₀ cost scale hk] with r hr stream
    intro bits v hv near bound lt a ha he' ha'
    apply stream
    apply entry77LetterStream
    exact hr bits v hv near bound lt a ha he' ha'
  let h := entry77EmptyPullback I moving.A.variety
  obtain ⟨ind,mult,rows,cm,compl,rel⟩ := entry76_empty W moving (0 : I → W.Point)
  have hcard : 0 < Fintype.card (Col I (PairIndex I)) :=
    Fintype.card_pos_iff.mpr ⟨.scalar⟩
  haveI : IsEmpty (PairIndex I) := ⟨fun j => isEmptyElim j.val.1⟩
  have hm : manyNodeFrameMark (0 : I → Fin 2 → ℂ) (0 : PairIndex I → ℂ) = 0 := Subsingleton.elim _ _
  haveI hN :
      let k := 2 * degreeBound p
      let d := (Fintype.card (Col I (PairIndex I)))^k
      let b := 100*d*k
      let w := tensorPower k (rawFrame Dchart.Ω₀.adjugate (manyNodeSplitB Dchart.Ω₀ Dchart.Ω₁)
        (manyNodeFrameMark (0 : I → Fin 2 → ℂ) (0 : PairIndex I → ℂ)))
      let F := fun r => stageSystem w (symmetryForms (Col I (PairIndex I)) k) d (level b d) (cutoff b) r (j r)
      ∀ r, NeZero ((Q484.Main.sampledIndex (F r) (pool r) (q r))^k) := by
    simp only [hm]
    exact instN
  have roots := chainChosenChart W W₀ reference moving h.G E skew unit (0 : I → W.Point) 0
    (S := h.S) h.f h.u h.v h.sq hb₀ hb₁ (WindowTorus.waveComult K) h.i
    (fun j => isEmptyElim j.val.1) (fun j => isEmptyElim j.val.1)
    emb hemb (fun j => isEmptyElim j.val.1) hgA hgB hetA hetB (funext fun j => isEmptyElim j)
    e alt comparison weil (fun _ j => isEmptyElim j.val.1) pairings image ⊤ ind mult ⊤ rows cm compl rel
    Dchart 0 0 g₂ Y imag ball prime place Csample ε hsample hε pole recvCount awayCount
    (2 * degreeBound p) _ (fun _ => .scalar) (symmetryForms (Col I (PairIndex I)) (2 * degreeBound p))
    j q pool hk hb hcard
  simp only [hm] at roots
  refine roots hdv sel hw lower ?_
  intro M hM hn
  letI : ∀ t, FiniteDimensional K (M t) := hM
  letI : ∀ t, Normal K (M t) := hn
  letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
  letI : ∀ t, IsScalarTower ℚ K (M t) := fun t => by infer_instance
  letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
  letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
  intro Q hQ fixing β₀ β c matchB
  exact ⟨Q,hQ,c,matchB,res.1 M hM hn Q hQ fixing β₀ β c matchB⟩

#print axioms Entry77Pure.chart
end Q484.Katz
