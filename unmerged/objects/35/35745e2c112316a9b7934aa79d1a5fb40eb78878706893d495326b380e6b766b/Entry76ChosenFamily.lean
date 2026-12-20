import Q484.Katz.Entry76Shared
import Q484.Katz.Entry77Nodes
import Q484.Katz.Entry77PureRows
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
local instance entry76ChosenPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
open Q484.Criterion NumberField
open scoped TensorProduct
attribute [local instance] WindowTorus.group WindowTorus.comm

variable (L : Type) [Field L] [CharZero L] [DecidableEq L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L]
    {T₀ : Type} [Field T₀] [CharZero T₀]
    (prime : ℕ) [Fact prime.Prime]

attribute [local instance] Entry77EmptyPullback.group Entry77EmptyPullback.comm
  Entry77EmptyPullback.finiteType Entry77EmptyPullback.sGroup Entry77EmptyPullback.sComm
  Entry77EmptyPullback.fMon Entry77EmptyPullback.uMon Entry77EmptyPullback.vMon
  Entry77EmptyPullback.iMono Entry77EmptyPullback.iMon

inductive Entry76Chosen : Matrix (Fin 2) (Fin 2) T₀ → Prop where
  | mk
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
                (let h := entry77EmptyPullback I moving.A.variety
                 chosenWindowNodes W W₀ reference moving h.G E 0 (S := h.S) h.f h.u h.v h.sq
                   (WindowTorus.waveComult K) h.i (fun j => isEmptyElim j.val.1)
                   (fun j => isEmptyElim j.val.1) U V (0 : MarkIndex I (PairIndex I) → ℂ) k b word initial j q pool hdv) ∧
                ∃ (D : ℕ) (cost : ℝ) (α β C D₀ : ℝ) (ef ep en nv cap : ℕ),
                  0 < β ∧ 0 ≤ C ∧ β+C+3 < D₀ ∧ 0 < D ∧ 0 < α ∧ α < 1/(b:ℝ) ∧ ∀ᶠ r in atTop,
                  prevBits b r (j r) ≤ (m r)^3 →
                  ∀ v ∈ equationSpace ℂ (F r), ‖w - v‖ ≤ ((2:ℝ)^((m r / 2)^5))⁻¹ →
                  ∀ h : ∀ i, anchor i < (m r)^D,
                  let y := fun i => (⟨anchor i,h i⟩ : Fin ((m r)^D))
                  let sub := equationSpace ℂ (F r)
                  let form := frameForm (coeff p)
                  let jet := transformedSample (fun _ => 1) (gridValue p) (gridVector k U) y
                  sub ⊓ LinearMap.ker form.toLinearMap < sub →
                  ∀ a : (Fin 5 → Fin ((m r)^D)) → FrameTensor I (PairIndex I) k,
                  (∀ i, a i ∈ sub) → (∀ i, form (a i) = 0) →
                  (∀ i, ‖jet (entry77Node I _ i) - a i‖ ≤ ((2:ℝ)^((m r)^4))⁻¹) →
                  DyadicEndpointInput prime place k ef ep en nv cap β C D₀ cost
                    (upperQ α (m r) (degree b r (j r))) (m r)
                    (receivingJet p 0 Bp 0 0 y =
                      Q484.Readout.pureCoordinates k (Q484.JointCrystal.jetDirection I (PairIndex I) T₀))) :
      Entry76Chosen Bp

theorem Entry76Chosen.pure {Bp : Matrix (Fin 2) (Fin 2) T₀} (h : Entry76Chosen L prime Bp) :
    Entry77Pure L prime Bp := by
  cases h with
  | @mk hBp I K _ _ _ _ _ _ _ _ _ W W₀ _ _ _ reference moving _ _ _ E skew unit
      hb₀ hb₁ J _ emb _ hemb hgA hgB hetA hetB e alt comparison weil pairings image _
      ball Γ planes place _ _ U V hu hd data =>
    exact Entry77Pure.chosen Bp hBp (I := I) W W₀ reference moving E skew unit
      hb₀ hb₁ emb hemb hgA hgB hetA hetB e alt comparison weil pairings image ball planes place U V hu hd data

#print axioms Entry76Chosen.pure
end Q484.Katz

namespace Q484.Katz.ModelData
section
open scoped Classical
open WeierstrassCurve
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency true
variable {p : ℕ} [Fact p.Prime]
variable (G : ModelData (algebraicClosure ℚ (PadicComplex p)) (PadicComplex p))

local instance entry76ChosenFamilyClosed (q : ℕ) [Fact q.Prime] :
    IsAlgClosed (algebraicClosure ℚ (PadicComplex q)) :=
  (IsAlgClosed.algebraicClosure_eq_bot_iff _ (PadicComplex q)).mp
    (algebraicClosure.algebraicClosure_eq_bot ℚ (PadicComplex q))

def entry76ChosenFamily : Prop := ∀ x y, G.family.admissible x y →
  ∃ (B : Matrix (Fin 2) (Fin 2) (PadicComplex p))
    (A : Matrix (Fin 2) (Fin 2) (algebraicClosure ℚ (PadicComplex p))),
    Entry76Chosen (algebraicClosure ℚ (PadicComplex p)) p B ∧
      B * (G.frobenius (shortModel x y)).transpose =
        A.map (algebraMap (algebraicClosure ℚ (PadicComplex p)) (PadicComplex p)) * B

theorem entry76_chosen_shared (src : G.entry76ChosenFamily) : G.entry76Shared := by
  intro x y ha
  obtain ⟨B,A,hB,comm⟩ := src x y ha
  exact ⟨B,A,hB.pure _ _,comm⟩

theorem entry76_chosen (hp : 5 ≤ p)
    (src : G.entry76ChosenFamily) (formula : G.Mohajer71)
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
  G.entry76_ideal_family hp (G.entry76_shared_ideals (G.entry76_chosen_shared src)) formula R act geometry sb83 sb810 sb86
#print axioms entry76_chosen
end

open scoped Classical
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
set_option maxHeartbeats 1800000
variable (G : ModelData (algebraicClosure ℚ (PadicComplex 11)) (PadicComplex 11))

theorem entry76_chosen_disc
    (src : G.entry76ChosenFamily) (formula : G.Mohajer71)
    (R : WeierstrassCurve (PadicComplex 11) → Type*) [∀ W, Ring (R W)]
    (act : ∀ W, R W →+* AddMonoid.End W.toAffine.Point)
    (geometry : ∀ (W : WeierstrassCurve (PadicComplex 11)) [W.IsElliptic],
      entry76Geometry W (act W))
    (sb83 : ∀ (W : WeierstrassCurve (PadicComplex 11)) [W.IsElliptic], G.ordinary W → G.value W = 0 →
      W.j ≠ 0 → W.j ≠ 1728 → Function.Surjective (Int.cast : ℤ → R W))
    (example77 : ∃! j : ℚ_[11], mohaDisc G.family j) :
    ∃! j : ℚ_[11], mohaDisc G.family j ∧ G.elevenZeroAt j ∧ Transcendental ℚ j :=
  G.entry76_ideal_disc (G.entry76_shared_ideals (G.entry76_chosen_shared src)) formula R act geometry sb83 example77
#print axioms entry76_chosen_disc
end Q484.Katz.ModelData

