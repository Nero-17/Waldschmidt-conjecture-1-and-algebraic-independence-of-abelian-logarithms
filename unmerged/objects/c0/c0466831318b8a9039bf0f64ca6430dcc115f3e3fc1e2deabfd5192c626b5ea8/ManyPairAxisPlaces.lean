import Q484.JointCrystal.ManyPairAxisActual
import Q484.SingleCrystal.ManyPairAxisFamily
namespace Q484.JointCrystal.ManyNodeVectorModel
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.Height Q484.HeightGrid WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Q484.Height.SigmaPeriods Q484.Crystal Q484.CrystalFull Q484.Signed.Direct
variable {S : Type} [Fintype S] [DecidableEq S] {d : ℕ} (h : Fin d ≃ Q484.CrystalFull.Letter S)
open IsLocalRing
open Q484.Upper
theorem manyPairAxisPlaces {L F V Γ : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field F] [NumberField F]
    [Algebra L F] {K : V → Type} [∀ v, NormedField (K v)] [∀ v, CharZero (K v)]
    [∀ v, CompleteSpace (K v)] [∀ v, IsUltrametricDist (K v)] [∀ v, IsAlgClosed (K v)]
    [∀ v, Algebra L (K v)] (σ : ∀ v, F →ₐ[L] K v) (R : ∀ v, Subring (K v)) [∀ v, IsLocalRing (R v)]
    [∀ v, HenselianRing (R v) (maximalIdeal (R v))] (ℓ : ℕ)
    [∀ v, CharP (ResidueField (PowerSeries (R v))) ℓ]
    (mem : ∀ v, ∀ a : K v, a ∈ R v ↔ ‖a‖ ≤ 1)
    (hp : ℓ.Prime) (c d₀ : ∀ v, Option S → Fin 5 → R v) (C D₀ : Option S → Fin 5 → L)
    (eqC : ∀ v s, ((σ v).toRingHom.comp (algebraMap L F)) ∘ C s = (R v).subtype ∘ c v s)
    (eqD : ∀ v s, ((σ v).toRingHom.comp (algebraMap L F)) ∘ D₀ s = (R v).subtype ∘ d₀ v s)
    [∀ v s, ((jetModelFive (c v s) (d₀ v s)).map (Polynomial.evalRingHom 0)).IsElliptic]
    (count : ∀ v s, ∀ n : ℕ, ¬ ℓ ∣ n → Nat.card {T :
      ((jetModelFive (C s) (D₀ s)).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom ((σ v).toRingHom.comp (algebraMap L F))))).toAffine.Point //
        n • T = 0} = n^2)
    (u : L) (hu : ∀ v, ‖((σ v).toRingHom.comp (algebraMap L F)) u‖ < 1)
    (e : ∀ v, PowerSeries (R v) →+* K v) (ex : ∀ v, e v PowerSeries.X = ((σ v).toRingHom.comp (algebraMap L F)) u)
    (es : ∀ v, ∀ s : PowerSeries (R v), HasSum (fun n : ℕ => (R v).subtype (PowerSeries.coeff n s) * (((σ v).toRingHom.comp (algebraMap L F)) u)^n) (e v s))
    (n : ℕ) [NeZero n] (hn : 0 < n) (prime : ¬ ℓ ∣ n)
    (ρ : Γ → CoordinateAut (Q484.CrystalFull.Letter S) n) :
    let J := fun s => jetModelFive (C s) (D₀ s)
    let A := fun s => (J s).c₄ * Polynomial.C (12:L)⁻¹
    let GD := fun s => (J s).c₆ * Polynomial.C (216:L)⁻¹
    let W := fun s => ((J s).map (Polynomial.evalRingHom u)).toAffine
    let W' := fun s => ((J s).map (Polynomial.evalRingHom 0)).toAffine
    ∀ (disc : ∀ s, (A s^3-27*GD s^2).eval 0 ≠ 0) [∀ i, (W i).IsElliptic] [∀ i, (W' i).IsElliptic]
    (β : ∀ i, killedBy n ((markedShort ((W i).c₄/12) ((W i).c₆/216)).baseChange F).Point ≃+ ZMod n × ZMod n)
    (β' : ∀ i, killedBy n ((markedShort ((W' i).c₄/12) ((W' i).c₆/216)).baseChange F).Point ≃+ ZMod n × ZMod n)
    (P : (Fin d → ZMod n) → ManyNodePoints (fun i => markedShort ((W i).c₄/12) ((W i).c₆/216)) F n)
    (P' : (Fin d → ZMod n) → ManyNodePoints (fun i => markedShort ((W' i).c₄/12) ((W' i).c₆/216)) F n)
    (hy : ∀ y i j, (β i).symm (manyPairAxisCol h n y i j) = P y i j)
    (hy' : ∀ y i j, (β' i).symm (manyPairAxisCol h n y i j) = P' y i j)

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
    (M₀ : Option S → ManyNodeVectorModel L)
    (data₀ : ∀ i, MarkedArchClassical (M₀ i).E (M₀ i).e (M₀ i).s (M₀ i).c ((W' i).c₄/12))
    (φ₀ : ∀ i, (M₀ i).A.pointsOver F →+ Point ((markedShort ((W' i).c₄/12) ((W' i).c₆/216)).baseChange F))
    (inj₀ : ∀ i, Function.Injective (φ₀ i))
    (compat₀ : ∀ i z x y h, φ₀ i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (M₀ i).e ⁻¹ᵁ U L 2, pivotRatios (M₀ i).e 2 z hy = ![x,y,1])
    (deg₀ : ∀ i, (M₀ i).E.degree = 1) 
    (β₀ : ∀ i, killedBy n ((M₀ i).A.pointsOver F) ≃+ ZMod n × ZMod n)
    (q₀ : ∀ i, killedBy n ((markedShort ((W' i).c₄/12) ((W' i).c₆/216)).baseChange F).Point → killedBy n ((M₀ i).A.pointsOver F))
    (hq₀ : ∀ i p, φ₀ i (q₀ i p).val = p.val),
    let av := manyPairValues P (manyPairVectorFamily M₁ (fun i => markedShort ((W i).c₄/12) ((W i).c₆/216)) β₁ q₁ P)
    let a'v := manyPairValues P' (manyPairVectorFamily M₀ (fun i => markedShort ((W' i).c₄/12) ((W' i).c₆/216)) β₀ q₀ P')
    ∃ (shift : V → Equiv.Perm (Multiplicative (Fin d → ZMod n)))
      (δ : V → CoordinateAut (Q484.CrystalFull.Letter S) n),
      (∀ v y,
        (manyPairValid P ((shift v).symm y).toAdd ↔ manyPairValid P' y.toAdd) ∧
        (manyPairValid P' y.toAdd → manyPairAxisGeometry h ((σ v).toRingHom.comp (algebraMap L F)) A GD disc
          (R v).subtype (σ v).toRingHom (e v) (a'v y.toAdd) (av ((shift v).symm y).toAdd))) ∧
      ∀ v g (y : Fin d → ZMod n), (curveBoxTransport (manyNodeBoxMatrix n h (ρ g * δ v)).val
        (manyNodeBoxMatrix n h (ρ g * δ v)).isUnit).toEquiv y =
      (curveBoxTransport (manyNodeBoxMatrix n h (ρ g)).val (manyNodeBoxMatrix n h (ρ g)).isUnit).toEquiv
        (shift v (Multiplicative.ofAdd y)).toAdd := by
  intro J A GD W W' disc iw iw' β β' P P' hy hy' τ M₁ data₁ φ₁ inj₁ compat₁ deg₁ β₁ q₁ hq₁ M₀ data₀ φ₀ inj₀ compat₀ deg₀ β₀ q₀ hq₀ av a'v
  let D := fun (v : V) s => ((jetModelFive (c v s) (d₀ v s)).map
    (Polynomial.aeval (PowerSeries.X : PowerSeries (R v)) : Polynomial (R v) →ₐ[R v] PowerSeries (R v)).toRingHom).map (residue (PowerSeries (R v)))
  let Rel := fun (v : V) (shift : Equiv.Perm (Multiplicative (Fin d → ZMod n))) => ∀ y,
    (manyPairValid P (shift.symm y).toAdd ↔ manyPairValid P' y.toAdd) ∧
    (manyPairValid P' y.toAdd → manyPairAxisGeometry h ((σ v).toRingHom.comp (algebraMap L F)) A GD disc
      (R v).subtype (σ v).toRingHom (e v) (a'v y.toAdd) (av (shift.symm y).toAdd))
  refine manyPairAxisFamily (G:=fun v i => killedBy n (D v i).toAffine.Point) h ρ Rel ?_
  intro v
  exact manyPairAxisActual h (σ v) (R v) ℓ (mem v) hp (c v) (d₀ v) C D₀ (eqC v) (eqD v)
    (count v) u (hu v) (e v) (ex v) (es v) n hn prime disc β β' P P' hy hy' τ
    M₁ data₁ φ₁ inj₁ compat₁ deg₁ β₁ q₁ hq₁ M₀ data₀ φ₀ inj₀ compat₀ deg₀ β₀ q₀ hq₀
#print axioms manyPairAxisPlaces
end
end Q484.JointCrystal.ManyNodeVectorModel
