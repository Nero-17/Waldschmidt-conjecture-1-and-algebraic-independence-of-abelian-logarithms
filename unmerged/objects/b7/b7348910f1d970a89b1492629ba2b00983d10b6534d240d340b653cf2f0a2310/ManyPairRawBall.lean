import Q484.SignedFull.CountFromFixedPeriods
import Q484.CrystalFull.JetModelInterpolateBall
import Q484.Crystal.SeriesEvaluation
import Q484.CrystalFull.JetModelComplete
import Q484.JointCrystal.ManyPairRawEmbedding
import Q484.JointCrystal.ManyPairRawPlaces
import Q484.Division.Receive
namespace Q484.JointCrystal.ManyNodeVectorModel
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.Height Q484.HeightGrid WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Q484.Height.SigmaPeriods Q484.Crystal Q484.CrystalFull Q484.Signed.Direct
variable {S : Type} [Fintype S] [DecidableEq S] {d : ℕ} (h : Fin d ≃ Q484.CrystalFull.Letter S)
open IsLocalRing
open Q484.Scales Q484.Smooth Q484.Mixed Filter
open IsDedekindDomain
open scoped NumberField
def PairRawBallStage {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    (C D₀ : Option S → Fin 5 → L) (u : L) (ℓ : ℕ) [Fact ℓ.Prime]
    (seq : ℕ → ℕ) (b : ℝ) (i : ℕ) : Prop :=
    let J := fun s => jetModelFive (C s) (D₀ s)
    let A := fun s => (J s).c₄ * Polynomial.C (12:L)⁻¹
    let GD := fun s => (J s).c₆ * Polynomial.C (216:L)⁻¹
    let cap := (seq i:ℝ)*smoothR (seq i)^b
    let bound := (seq i:ℝ)*smoothR (seq i)^(b+1)
    let field := fun l => frameManyW (fun j => (A j.1).eval u) (fun _ j => Empty.elim j) (manyPairUnit h L l)
    ∀ {D : Type} [Field D] [Countable D] [Algebra L D] [Algebra.IsAlgebraic L D]
      [IsAlgClosed D] [Algebra D ℂ]
      (periods : ∀ s, let W := ((J s).map (Polynomial.evalRingHom 0)).toAffine
        ∃ (exp : ℂ →+ ((W.baseChange D).baseChange ℂ).Point) (Λ : ℤ × ℤ →+ ℂ),
        Function.Surjective exp ∧ Function.Injective Λ ∧ ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
    {F Y U₀ : Type} [DecidableEq Y] [Field F] [NumberField F]
    [Algebra L F]
    (place : Ideal (𝓞 L)) [place.IsMaximal] [place.LiesOver (Ideal.span {(ℓ : ℤ)})],
    let V := ↥(primesOverFinset place (𝓞 F))
    let Recv := receiveField F ℓ place
    let ρ := fun v : V => algebraMap F (Recv v)
    ∃ (K : V → Type) (_ : ∀ v, NontriviallyNormedField (K v))
      (_ : ∀ v, CharZero (K v)) (_ : ∀ v, CompleteSpace (K v))
      (_ : ∀ v, IsUltrametricDist (K v)) (_ : ∀ v, IsAlgClosed (K v))
      (_ : ∀ v, NormedAlgebra ℚ_[ℓ] (K v)) (_ : ∀ v, Algebra L (K v))
      (τ : ∀ v, receiveField F ℓ place v →+* K v) (σ : ∀ v, F →ₐ[L] K v),
    (∀ v a, ‖τ v a‖ = ‖a‖) ∧
    (∀ v a, τ v (algebraMap ℚ_[ℓ] (receiveField F ℓ place v) a) = algebraMap ℚ_[ℓ] (K v) a) ∧
    (∀ v x, τ v (algebraMap F (receiveField F ℓ place v) x) = σ v x) ∧
    ∃ he : ∀ v x, ‖σ v x‖ = ‖ρ v x‖,
    let R := fun v => traceTransportBall (K v)
    ∀ (hc : ∀ v s j, ‖ρ v (algebraMap L F (C s j))‖ ≤ 1)
      (hd : ∀ v s j, ‖ρ v (algebraMap L F (D₀ s j))‖ ≤ 1)
      (hu : ∀ v, ‖ρ v (algebraMap L F u)‖ < 1),
    let c := fun v s j => (⟨σ v (algebraMap L F (C s j)), (he v _).trans_le (hc v s j)⟩ : R v)
    let d₀ := fun v s j => (⟨σ v (algebraMap L F (D₀ s j)), (he v _).trans_le (hd v s j)⟩ : R v)
    ∀ (hΔ : ∀ v s, ‖ρ v (algebraMap L F (((J s).map (Polynomial.evalRingHom 0)).Δ))‖ = 1)
    (n : ℕ) [NeZero n] (hn : 0 < n) (prime : ¬ ℓ ∣ n),
    let W := fun s => ((J s).map (Polynomial.evalRingHom u)).toAffine
    ∀ (disc : ∀ s, (A s^3-27*GD s^2).eval 0 ≠ 0) [∀ i, (W i).IsElliptic]
    (P : Y → ManyNodePoints (fun i => markedShort ((W i).c₄/12) ((W i).c₆/216)) F n)
    (τ : F →ₐ[L] ℂ)
    (M₁ : Option S → ManyNodeVectorModel L)
    (data₁ : ∀ i, MarkedArchClassical (M₁ i).E (M₁ i).e (M₁ i).s (M₁ i).c ((W i).c₄/12))
    (φ₁ : ∀ i, (M₁ i).A.pointsOver F →+ Point ((markedShort ((W i).c₄/12) ((W i).c₆/216)).baseChange F))
    (inj₁ : ∀ i, Function.Injective (φ₁ i))
    (compat₁ : ∀ i z x y h, φ₁ i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (M₁ i).e ⁻¹ᵁ U L 2, pivotRatios (M₁ i).e 2 z hy = ![x,y,1])
    (deg₁ : ∀ i, (M₁ i).E.degree = 1) 
    (β₁ : ∀ i, killedBy n ((M₁ i).A.pointsOver F) ≃+ ZMod n × ZMod n)
    (q₁ : ∀ i, killedBy n ((markedShort ((W i).c₄/12) ((W i).c₆/216)).baseChange F).Point → killedBy n ((M₁ i).A.pointsOver F))
    (hq₁ : ∀ i p, φ₁ i (q₁ i p).val = p.val)
    (f : U₀ → MvPolynomial (Unit × Q484.Height.MarkedProjection.P (fun _ : Option S × Fin 2 => Empty)) L)
    (J₁ deg bits : ℕ) (im : L) (_him : im^2 = -1)
    (_hd : ∀ z, (f z).totalDegree ≤ deg)
    (_hf : ∀ z m, ∃ x y : ℤ, (2:L)^bits * (f z).coeff m = (x:L)+(y:L)*im),
    (deg:ℝ) ≤ cap → (bits:ℝ) ≤ cap → (J₁:ℝ) ≤ cap →
    let av := manyPairValues P (manyPairVectorFamily M₁ (fun i => markedShort ((W i).c₄/12) ((W i).c₆/216)) β₁ q₁ P)
    ∀ v z x y, ‖ρ v (productJet J₁ (fun w => jetAtPoint (denom (fun _ : Option S × Fin 2 => Empty)) field f (point (manyPairValid P w) (av w)) z) x y)‖ ≤ (2:ℝ)^bound
theorem manyPairRawBall {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    (C D₀ : Option S → Fin 5 → L) (u : L) (ℓ : ℕ) [Fact ℓ.Prime]
    {seq Δ : ℕ → ℕ} (paper : PaperScale seq Δ) (b : ℝ) :
    ∀ᶠ i in atTop, PairRawBallStage h C D₀ u ℓ seq b i := by
  refine (manyPairRawPlaces h C D₀ u ℓ paper b).mono ?_
  intro i run
  unfold PairRawBallStage
  intro J A GD cap bound field D _ _ _ _ _ _ periods F Y U₀ _ _ _ _ place _ _ V Recv ρ
  obtain ⟨K, nk, ck, comp, ultra, alg, padic, la, τ, σ, hτ, ha, hs, he⟩ :=
    manyPairRawEmbedding F ℓ place
  refine ⟨K, nk, ck, comp, ultra, alg, padic, la, τ, σ, hτ, ha, hs, he, ?_⟩
  intro R hc hd hu c d₀ hΔ
  letI good : ∀ v s, ((jetModelFive (c v s) (d₀ v s)).map (Polynomial.evalRingHom 0)).IsElliptic := by
    intro v s
    apply jetModelInterpolate_elliptic ((σ v).toRingHom.comp (algebraMap L F))
      ((J s).map (Polynomial.evalRingHom 0)) (c v s) (d₀ v s)
    · unfold J
      rw [jetModelFive_center]
      funext j
      fin_cases j <;> rfl
    · exact (he v _).trans (hΔ v s)
  letI : ∀ v, HenselianRing (R v) (maximalIdeal (R v)) :=
    fun v => jetModelComplete_henselian (K v)
  have hπ (v : V) : ‖(ℓ : K v)‖ = 1/(ℓ:ℝ) := by
    rw [← map_natCast (algebraMap ℚ_[ℓ] (K v)),norm_algebraMap,norm_one,mul_one,Padic.norm_p,one_div]
  letI : ∀ v, CharP (ResidueField (PowerSeries (R v))) ℓ :=
    fun v => jetModelSeriesChar (hπ v)
  have hu' (v : V) : ‖((σ v).toRingHom.comp (algebraMap L F)) u‖ < 1 :=
    (he v _).trans_lt (hu v)
  choose ev ex es using fun v => Q484.Crystal.series_evaluation (R v).subtype
    (fun a => a.property) _ (hu' v)
  refine run (Y:=Y) (U₀:=U₀) ρ σ (fun v x => (he v x).symm) R
    (fun _ _ => Iff.rfl) (Fact.out : ℓ.Prime) c d₀ (fun _ _ => rfl) (fun _ _ => rfl) ?_ hu' ev ex es
  intro v s n hn
  obtain ⟨exp, Λ, onto, inj, ker⟩ := periods s
  let φ := (σ v).toRingHom.comp (algebraMap L F)
  have eq : (J s).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ)) =
      ((J s).map (Polynomial.evalRingHom 0)).map φ := by
    have h (P : Polynomial L) : (P.map φ).eval 0 = φ (P.eval 0) := by
      have heval : (P.map φ).eval (φ 0) = φ (P.eval 0) := Polynomial.eval_map_apply φ 0
      rwa [map_zero] at heval
    ext1 <;> exact h _
  unfold J at eq
  rw [eq]
  exact countFromFixedPeriods φ _ exp Λ onto inj ker n
    (Nat.pos_of_ne_zero (fun hz => hn (hz.symm ▸ dvd_zero ℓ)))
#print axioms manyPairRawBall
end
end Q484.JointCrystal.ManyNodeVectorModel
