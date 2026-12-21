import Q484.Katz.Entry77Family
import Q484.Katz.Entry76NodesPure
import Q484.SingleCrystal.CurveActualWave
import Q484.Katz.Entry76Rows
import Q484.Katz.Entry76Empty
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
local instance entry77PurePrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
open Q484.Criterion NumberField
open scoped TensorProduct
attribute [local instance] WindowTorus.group WindowTorus.comm

variable (L : Type) [Field L] [CharZero L] [DecidableEq L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L]
    {T₀ : Type} [Field T₀] [CharZero T₀]
    (prime : ℕ) [Fact prime.Prime]

inductive Entry77Pure : Matrix (Fin 2) (Fin 2) T₀ → Prop where
  | mk
    (Bp : Matrix (Fin 2) (Fin 2) T₀) (hBp : Bp.det = 1)
        {I K : Type} [IsEmpty I] [LinearOrder I] [Fintype I]
      [Field K] [NumberField K]  [Algebra K L] [IsGalois K L]
       [Algebra L ℂ]
       [DecidableEq K] (W W₀ : WeierstrassCurve.Affine K) [W.IsElliptic]
      [Algebra K ℂ] [IsScalarTower K L ℂ]
      (reference : CurvePresentation W₀ L) (moving : CurvePresentation W L)
      [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
      (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
      [LocallyOfFiniteType G.hom]
    
    [Finite (PairIndex I)]
        (E : Matrix (Fin 2) (Fin 2) ℤ)
        (skew : ∀ i j, E i j = -E j i) (unit : IsUnit E.det)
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
        (U V : Matrix (Fin 2) (Fin 2) ℂ)
        (hu : U.det ≠ 0) (hd : V.det = 1)
        (data :
          ∀ (p : MvPolynomial (MarkIndex I (PairIndex I) ⊕ (Fin 2 × Fin 2)) ℚ)
            (anchor : MarkIndex I (PairIndex I) ⊕ Fin 5 → ℕ), anchorValue p anchor ≠ 0 →
            let k := 2 * degreeBound p
            let d := (Fintype.card (Col I (PairIndex I)))^k
            let w := tensorPower k (rawFrame U V (0 : MarkIndex I (PairIndex I) → ℂ))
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
                Entry76NodesPure W W₀ reference moving E U V (0 : MarkIndex I (PairIndex I) → ℂ) k b word initial j q pool hdv ∧
                ∃ (D : ℕ) (cost : ℝ) (α β C D₀ : ℝ) (ef ep en nv cap : ℕ),
                  0 < β ∧ 0 ≤ C ∧ β+C+3 < D₀ ∧ 0 < D ∧ 0 < α ∧ α < 1/(b:ℝ) ∧ ∀ᶠ r in atTop,
                  prevBits b r (j r) ≤ (m r)^3 →
                  ∀ v ∈ equationSpace ℂ (F r), ‖w - v‖ ≤ ((2:ℝ)^((m r / 2)^5))⁻¹ →
                  ∀ h : ∀ i, anchor i < (m r)^D,
                  ∃ (c : Node I (PairIndex I) ((m r)^D) → Cross I (PairIndex I) ℂ) (c₀ z : Cross I (PairIndex I) T₀),
                    WindowDyadicRows prime place k ef ep en nv cap β C D₀ cost
                      (upperQ α (m r) (degree b r (j r)))
                  p 0 Bp U (F r) (m r) (fun i => ⟨anchor i,h i⟩) c c₀ z) :
      Entry77Pure Bp

theorem Entry77Pure.ideal [Algebra L T₀] [IsScalarTower ℚ L T₀]
    {Bp : Matrix (Fin 2) (Fin 2) T₀} (h : Entry77Pure L prime Bp) :
    Bp.det = 1 ∧ ∀ p : MvPolynomial (Fin 2 × Fin 2) L,
      MvPolynomial.aeval (fun ij => Bp ij.1 ij.2) p = 0 ↔
        MvPolynomial.X (0,0) * MvPolynomial.X (1,1) -
        MvPolynomial.X (0,1) * MvPolynomial.X (1,0) - 1 ∣ p := by
  cases h with
  | @mk hBp I K _ _ _ _ _ _ _ _ _ W W₀ _ _ _ reference moving _ _ G _ _ _ _ E skew unit
      S f u v sq _ _ _ _ _ hb₀ hb₁ i _ _ J _ emb _ hemb hgA hgB hetA hetB e alt comparison weil
      pairings image _ ball Γ planes place _ _ U V hu hd data =>
    haveI : IsEmpty (PairIndex I) := ⟨fun j => isEmptyElim j.val.1⟩
    let P : I → W.Point := fun j => isEmptyElim j
    obtain ⟨indep,multiple,rowProj,nonCM,complement,relative⟩ := entry76_empty W moving P
    refine ⟨hBp,entry77_family planes (-E 0 1) (0 : MarkIndex I (PairIndex I) → T₀)
      Bp hBp U V 0 hu hd ?_⟩
    refine actual_curve_wave W W₀ reference moving G 1 one_ne_zero E skew unit P 0 f u v sq hb₀ hb₁
      i (fun j => isEmptyElim j) (fun j => isEmptyElim j)
      emb hemb (fun j => isEmptyElim j) hgA hgB hetA hetB (funext fun j => isEmptyElim j)
      e alt comparison weil (fun _ j => isEmptyElim j) pairings image ⊤ indep multiple ⊤
      rowProj nonCM complement relative ball prime place 0 Bp U V 0 hu (hd.trans_ne one_ne_zero) ?_
    dsimp only
    intro p anchor nz hk hb j q pool ht hdeg sel he hw lower scale bounds instP instN hdv
    have res := data p anchor nz hk hb j q pool ht hdeg sel he hw lower scale bounds hdv
    refine ⟨Entry76NodesPure.actual W W₀ reference moving G E 0 f u v sq (WindowTorus.waveComult _)
      i (fun j => isEmptyElim j) (fun j => isEmptyElim j) U V 0 _ _ _ _ j q pool hdv res.1,?_⟩
    obtain ⟨D',cost,a',β,C,D₀,ef,ep,en,nv,cap,hβ,hC,hD₀,hD',ha',hlt,hrows⟩ := res.2
    refine ⟨D',cost,a',β,C,D₀,ef,ep,en,nv,cap,hβ,hC,hD₀,hD',ha',hlt,?_⟩
    filter_upwards [hrows] with r hr
    intro bits v' hv near bound
    obtain ⟨c,c₀,z,hz⟩ := hr bits v' hv near bound
    exact ⟨c,c₀,z,WindowDyadicRows.toWave hz⟩

#print axioms Entry77Pure.ideal
end Q484.Katz
