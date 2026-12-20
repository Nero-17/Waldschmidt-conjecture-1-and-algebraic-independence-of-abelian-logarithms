import Q484.Katz.Entry77MinorChart
import Q484.Katz.Entry77BuildGeometry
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
local instance entry77PriceChartPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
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
theorem Entry77Pure.priceChart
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
        (price : ∃ Csample : ℝ, 0 ≤ Csample ∧ Entry77PointPrice W W₀ reference.A moving.A reference.betti moving.betti reference.b moving.b prime place Dchart g₂ Y imag Csample)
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
                ∃ (D : ℕ) (cost : ℝ) (α β C D₀ : ℝ) (ef en nv cap : ℕ) (power : ℝ) (ex : ℕ) (fieldBound : ℝ), 2 ≤ cap ∧ 0 ≤ power ∧ power < cost ∧
                  0 < β ∧ 0 < C ∧ β+C+3 < D₀ ∧ 0 < D ∧ 0 < α ∧ α < 1/(b:ℝ) ∧ ∀ᶠ r in atTop,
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
                  Entry77UnifiedMinor prime place K k ef en nv D₀ α power ex fieldBound (m r) (degree b r (j r))
                    (receivingJet p 0 Bp 0 0 y =
                      Q484.Readout.pureCoordinates k (Q484.JointCrystal.jetDirection I (PairIndex I) T₀))) :
      Entry77Pure L prime Bp := by
  obtain ⟨Csample,hsample,price⟩ := price
  refine Entry77Pure.minorChart Bp hBp (I:=I) W W₀ reference moving E skew unit hb₀ hb₁ emb hemb hgA hgB
    hetA hetB e alt comparison weil pairings image ball planes place Dchart g₂ Y imag Csample 1 hsample
    zero_lt_one 1 1 (Fintype.card (CurveBoxBlock I)) hu hd ?_
  dsimp only
  intro p anchor nz hk hb j q pool ht hdeg sel he hw lower scale bounds instP instN hdv
  refine ⟨entry77BuildGeometry W W₀ reference moving place Dchart g₂ Y imag Csample 1 _ _ ?_ price,
    data p anchor nz hk hb j q pool ht hdeg sel he hw lower scale bounds hdv⟩
  filter_upwards [bounds] with r hr
  exact fun hm => hr.2.2.2 ((Fact.out : prime.Prime).dvd_of_dvd_pow hm)
#print axioms Entry77Pure.priceChart
end Q484.Katz
