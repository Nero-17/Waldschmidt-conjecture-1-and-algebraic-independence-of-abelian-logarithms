import Q484.JointCrystal.ManyPairAxisActual
import Q484.JointCrystal.ManyPairRawIntegral
import Q484.JointCrystal.ManyPairRawFamilyScale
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
def PairRawStage {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    (C D₀ : Option S → Fin 5 → L) (u : L) (ℓ : ℕ) [Fact ℓ.Prime]
    (seq : ℕ → ℕ) (b : ℝ) (i : ℕ) : Prop :=
    let J := fun s => jetModelFive (C s) (D₀ s)
    let A := fun s => (J s).c₄ * Polynomial.C (12:L)⁻¹
    let GD := fun s => (J s).c₆ * Polynomial.C (216:L)⁻¹
    let cap := (seq i:ℝ)*smoothR (seq i)^b
    let bound := (seq i:ℝ)*smoothR (seq i)^(b+1)
    let field := fun l => frameManyW (fun j => (A j.1).eval u) (fun _ j => Empty.elim j) (manyPairUnit h L l)
    ∀ {F K Y U₀ : Type} [DecidableEq Y] [Field F] [NumberField F]
    [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [IsAlgClosed K]
    [Algebra L F] [Algebra L K] (σ : F →ₐ[L] K) (R : Subring K) [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] [CharP (ResidueField (PowerSeries R)) ℓ]
    (mem : ∀ a : K, a ∈ R ↔ ‖a‖ ≤ 1)
    (hp : ℓ.Prime) (c d₀ : Option S → Fin 5 → R)
    (eqC : ∀ s, (σ.toRingHom.comp (algebraMap L F)) ∘ C s = R.subtype ∘ c s) (eqD : ∀ s, (σ.toRingHom.comp (algebraMap L F)) ∘ D₀ s = R.subtype ∘ d₀ s)
    [∀ s, ((jetModelFive (c s) (d₀ s)).map (Polynomial.evalRingHom 0)).IsElliptic]
    (count : ∀ s, ∀ n : ℕ, ¬ ℓ ∣ n → Nat.card {T :
      ((jetModelFive (C s) (D₀ s)).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom (σ.toRingHom.comp (algebraMap L F))))).toAffine.Point //
        n • T = 0} = n^2)
    (hu : ‖(σ.toRingHom.comp (algebraMap L F)) u‖ < 1) (e : PowerSeries R →+* K) (ex : e PowerSeries.X = (σ.toRingHom.comp (algebraMap L F)) u)
    (es : ∀ s : PowerSeries R, HasSum (fun n : ℕ => R.subtype (PowerSeries.coeff n s) * ((σ.toRingHom.comp (algebraMap L F)) u)^n) (e s))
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
    ∀ z x y, ‖σ (productJet J₁ (fun w => jetAtPoint (denom (fun _ : Option S × Fin 2 => Empty)) field f (point (manyPairValid P w) (av w)) z) x y)‖ ≤ (2:ℝ)^bound
theorem manyPairRawActual {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    (C D₀ : Option S → Fin 5 → L) (u : L) (ℓ : ℕ) [Fact ℓ.Prime]
    {seq Δ : ℕ → ℕ} (paper : PaperScale seq Δ) (b : ℝ) :
    ∀ᶠ i in atTop, PairRawStage h C D₀ u ℓ seq b i := by
  let J := fun s => jetModelFive (C s) (D₀ s)
  let A := fun s => (J s).c₄ * Polynomial.C (12:L)⁻¹
  refine (manyPairRawFamilyScale h A u ℓ paper b).mono ?_
  intro i run
  unfold PairRawStage
  intro JJ AA GD
  intro cap bound field F K Y U₀ _ _ _ _ _ _ _ _ _ _ _ σ R _ _ _ mem hp c d₀ eqC eqD _ count hu e ex es n _ hn prime W disc iw P τ M₁ data₁ φ₁ inj₁ compat₁ deg₁ β₁ q₁ hq₁ f J₁ deg bits im him hd hf hd' hb hj av
  let J₀ := fun s => jetModelFive (c s) (d₀ s)
  let W' := fun s => ((J s).map (Polynomial.evalRingHom 0)).toAffine
  let D := fun s => ((J₀ s).map (Polynomial.aeval (PowerSeries.X : PowerSeries R) : Polynomial R →ₐ[R] PowerSeries R).toRingHom).map (residue (PowerSeries R))
  obtain ⟨v₀,v₁,B₀,B₁,law₀,law₁,finish⟩ := manyPairMovingBase (d:=d) σ R ℓ mem hp c d₀ C D₀ eqC eqD count u hu e ex es n hn prime disc
  have card (i : Option S) : Nat.card {P : (D i).toAffine.Point // n • P = 0} = n^2 := by
    rw [← show Nat.card (killedBy n ((W' i).baseChange K).Point) = Nat.card {P : (D i).toAffine.Point // n • P = 0} from Nat.card_congr (v₀ i).toEquiv]
    have eq : ((J i).map (Polynomial.evalRingHom 0)).baseChange K = (J i).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom (σ.toRingHom.comp (algebraMap L F)))) := by
      ext1 <;> simp [J,jetModelFive,WeierstrassCurve.baseChange,WeierstrassCurve.map,σ.commutes]
    change Nat.card (killedBy n (((J i).map (Polynomial.evalRingHom 0)).baseChange K).toAffine.Point) = _
    rw [eq]
    exact count i n prime
  exact run M₁ W data₁ φ₁ inj₁ compat₁ deg₁ τ β₁ σ D v₁ card B₁ law₁ q₁ P hq₁ prime
    (manyPairRawIntegral σ R mem c d₀ C D₀ eqC eqD u hu) f J₁ deg bits im him hd hf hd' hb hj
#print axioms manyPairRawActual
end
end Q484.JointCrystal.ManyNodeVectorModel
