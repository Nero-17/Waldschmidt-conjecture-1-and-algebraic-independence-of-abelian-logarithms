import Q484.JointCrystal.ManyPairFixedForty
import Q484.JointCrystal.ManyPairScaledMask
namespace Q484.JointCrystal
open Q484.Scales Q484.SingleCrystal Filter
open Q484.Height.MarkedProjection Q484.CrystalFull Q484.Crystal MvPolynomial Matrix
noncomputable section
set_option maxHeartbeats 4300000
variable {S L K : Type} [Fintype S] [DecidableEq S] [Field L] [NumberField L]
  [NormedField K] [CharZero K] {d : ℕ}
local notation "Lab" => (fun _ : Option S × Fin 2 => Empty)
local notation "Axis" => ((Option S × Fin 2) × Fin 3)

variable (h : Fin d ≃ Letter S)

open Q484.HeightFull Q484.Smooth
local notation "Vars" => (Unit × P Lab)
variable [IsUltrametricDist K] [CompleteSpace K]
set_option backward.isDefEq.respectTransparency true
open IsLocalRing
variable {O : Type} [CommRing O] [IsDomain O] [CharZero O]
    {ℓ r : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O] [Algebra ℤ_[ℓ] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(ℓ:O)}) O]
    [IsAdicComplete (Ideal.span {(ℓ:MvPowerSeries (Fin 5) O)}) (MvPowerSeries (Fin 5) O)]
    [IsAdicComplete (Ideal.span {(ℓ:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 7000000
set_option maxRecDepth 12000
set_option Elab.async false
set_option autoImplicit false
open scoped Classical in
def PairMaskTarget (φ : L →+* K) (A D : Option S → Polynomial L)
    (i : traceTransportBall K →+* K) (B₀ : S → Matrix (Fin 2) (Fin 2) K)
    (t : L) (ℓ : ℕ) (ρ α c : ℝ) (seq deg : ℕ → ℕ) : Prop :=
    ∃ hn : ∀ s, (A s^3-27*D s^2).eval 0 ≠ 0,
    let r := fun s => jetStandardBase (σ := Fin d) φ (A s) (D s) (hn s)
    ∃ e : PowerSeries (traceTransportBall K) →+* K, e PowerSeries.X = φ t ∧
    (∀ s : PowerSeries (traceTransportBall K), HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ t)^n) (e s)) ∧
    ∀ W L₀ : ℝ, 0 ≤ W → (ℓ:ℝ) ≤ (2:ℝ)^W → 0 < L₀ → ‖φ t‖ / ρ ≤ (2:ℝ)^(-L₀) →
    ∀ᶠ n in atTop,
    let P₀ := precision α (seq n) (deg n)
    let R₀ := smoothR (seq n)
    let H := ⌈P₀ * R₀^(c+2)⌉₊
    ∀ {F V U : Type} [Field F] [Algebra L F] (σ : F →+* K),
    σ.comp (algebraMap L F) = φ →
    ∀ (lift : S × Fin 5 → V) (z : V → K)
    (_hz : ∀ j, fiveShears (fun l => z (lift (j,l))) = B₀ j)

    {ok ok₁ : Prop} (a a₁v : Values (F:=F) Lab) (_align : ok₁ ↔ ok)
    (J : ℕ) (q : U → MvPolynomial Vars L) (u : U) (k : Fin d → ℕ)
    (_hj : (Finsupp.equivFunOnFinite.symm k).degree < J)
    (_geometry : ok₁ →
      ∃ (Ω G : Option S × Fin 2 → Type) (_ : ∀ j, Field (Ω j)) (_ : ∀ j, CharZero (Ω j))
        (_ : ∀ j, Algebra K (Ω j)) (_ : ∀ j, AddCommGroup (G j))
        (a₁ a₃ b₂ : Option S → PowerSeries (traceTransportBall K)) (x y b : Option S × Fin 2 → PowerSeries (traceTransportBall K)),
      (a.X = 0) ∧
    (∀ j, σ (a.W j) = i (PowerSeries.constantCoeff (x j)) +
      i (PowerSeries.constantCoeff (b₂ j.1))/12) ∧
    (∀ j, σ (a.W' j) = 2*i (PowerSeries.constantCoeff (y j)) +
      i (PowerSeries.constantCoeff (a₁ j.1))*i (PowerSeries.constantCoeff (x j)) +
      i (PowerSeries.constantCoeff (a₃ j.1))) ∧
    (∀ j, σ (a.B j) = i (PowerSeries.constantCoeff (b j)) +
      i (PowerSeries.constantCoeff (a₁ j.1))/2) ∧
      (a₁v.X = 0) ∧
    (∀ j, σ (a₁v.W j) = e (x j) + e (b₂ j.1)/12) ∧
    (∀ j, σ (a₁v.W' j) = 2*e (y j) + e (a₁ j.1)*e (x j) + e (a₃ j.1)) ∧
    (∀ j, σ (a₁v.B j) = e (b j) + e (a₁ j.1)/2) ∧
    ( ∀ j : Option S × Fin 2, let z := jetLongNumerator (a₁ j.1) (a₃ j.1) (b₂ j.1) (x j) (y j) (b j); Nonempty (JetMarkedSection K (Ω j) (G j) (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) (r j.1).c (r j.1).B (r j.1).α (r j.1).β))),

    let f := fun v => manyPairJetSource (q v)
    ∀ D₀ b₀ : ℕ, (f u).totalDegree ≤ D₀ → 0 < b₀ →
    MvPolynomial.C (b₀ : L) * f u ∈ jetIntegral _ (integralClosure ℤ L).toSubring →
    (D₀:ℝ) ≤ P₀*R₀^c → (J:ℝ) ≤ P₀*R₀^c → Real.log b₀ ≤ P₀*R₀^c →
    let Q := fun v => jetManyTransport Prod.fst A D (f v) t H
    let raw := σ (Q484.HeightFull.jetAtPoint (denom Lab)
      (fun l => frameManyW (fun j => (A j.1).eval t) (fun _ j => Empty.elim j) (manyPairUnit h L l))
      q (point ok₁ a₁v) u k)
    let poly := eval z (MvPolynomial.map σ (manyPairSymbolicJet (denom Lab)
      (manyPairSymbolicW h lift F (fun j => (A j.1).eval 0))
      (fun v => rename (manyPairJetRename S) (Q v)) (point ok a) u k))
    ∀ m : ℝ, 0 ≤ m → ‖raw‖ ≤ (2:ℝ)^m →
    Q484.Tensor.localPair ((2:ℝ)^m) ((2:ℝ)^(-40*P₀)) raw poly
open scoped Classical in
theorem manyPairFixedMask [IsAlgClosed K] [Algebra K ℂ] (φ : L →+* K)
    (ξi ξ₀ : Option S × Fin 2 → Fin d → Fin 2 → K)
    {k : Type*} [Field k] [Finite k] (π : O →+* k)
    (ker : RingHom.ker π = Ideal.span {(ℓ:O)}) (card : Nat.card k = ℓ^r)
    (f : O →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (Eref : WeierstrassCurve O)
    (E₀ : WeierstrassCurve L) (E : Option S → WeierstrassCurve L)
    (periods : let W := (E₀.map φ).toAffine
      ∃ (exp : ℂ →+ ((W.baseChange K).baseChange ℂ).Point) (Λ : ℤ × ℤ →+ ℂ),
        Function.Surjective exp ∧ Function.Injective Λ ∧ ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
    (hΔ : ‖φ E₀.Δ‖ = 1)
    (h₀ : ∀ k, ‖φ (jetModelCoeffs E₀ k)‖ ≤ 1)
    (t : L) (hu : t ≠ 0) (ρ : ℝ) (hr : ‖φ t‖ < ρ) (hr' : ρ < 1)
    (hd : ∀ j k, ‖φ (jetModelCoeffs (E j) k) - φ (jetModelCoeffs E₀ k)‖ ≤ ‖φ t‖)
    (refClose : ∀ k, ‖φ (jetModelCoeffs E₀ k) - f (jetModelCoeffs Eref k)‖ < 1) 
    [Eref.IsElliptic] (models : Option S → WeierstrassCurve (traceTransportBall K)) [∀ j, (models j).IsElliptic]
    (base : ∀ k, φ (jetModelCoeffs E₀ k) = (traceTransportBall K).subtype (jetModelCoeffs (models none) k))
    (ends : ∀ j k, φ (jetModelCoeffs (E j) k) = (traceTransportBall K).subtype (jetModelCoeffs (models j) k))
    (red : ∀ j, (models j).map (residue _) = Eref.map ((residue (traceTransportBall K)).comp (f.codRestrict (traceTransportBall K) hf)))
    (B₀ : S → Matrix (Fin 2) (Fin 2) K)
    (cmp : ∀ s, CrystalShortCompare ℓ r (models none) (models (some s))
      ((jetModelUniversal Eref).map (traceIntegralConstant f hf)) (B₀ s))
    {seq deg : ℕ → ℕ} (paper : PaperScale seq deg) {α c : ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c) :
    let i := (traceTransportBall K).subtype
    let C := jetModelCoeffs E₀
    let slope := fun j => jetModelSlope E₀ (E j) t
    let A := fun j => (jetModelFive C (slope j)).c₄ * Polynomial.C (12:L)⁻¹
    let D := fun j => (jetModelFive C (slope j)).c₆ * Polynomial.C (216:L)⁻¹
    PairMaskTarget h φ A D i B₀ t ℓ ρ α c seq deg := by

  intro i C slope A D
  have src := manyPairFixedForty φ Prod.fst ξi ξ₀ (manyPairUnitAxis h) π ker card f hf inj hπ
    Eref E₀ E periods hΔ h₀ t hu ρ hr hr' hd refClose models base ends red B₀ cmp
  unfold ManyPairFixedResults at src
  have data := src.choose_spec.choose_spec.2
  have hn : ∀ s, (A s^3-27*D s^2).eval 0 ≠ 0 := data.choose
  let T := data.choose_spec.choose
  have window := data.choose_spec.choose_spec.2.1
  have hT := data.choose_spec.choose_spec.2.2
  have mask := manyPairScaledMask h φ A D hn i ρ (ℓ:ℝ) ξi ξ₀ T window
    (Fact.out : ℓ.Prime) (by simpa only [one_div] using hπ) paper hα hc t hr
  let e := mask.choose
  have es := mask.choose_spec.2.1
  have bound := mask.choose_spec.2.2
  unfold PairMaskTarget
  refine ⟨hn,?_⟩
  intro row
  apply _root_.Exists.intro e
  refine ⟨mask.choose_spec.1,es,?_⟩
  intro W L₀ hW hw hL hl
  refine (bound W L₀ hW hw hL hl).mono ?_
  intro n step
  intro P₀ R₀ H F V U _ _ σ hφ lift z hz
  exact step (V:=V) (U:=U) σ hφ lift B₀ z hz (hT e es)
#print axioms manyPairFixedMask
end
end Q484.JointCrystal



