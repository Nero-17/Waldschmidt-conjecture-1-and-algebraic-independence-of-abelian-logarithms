import Q484.JointCrystal.ManyPairAxisGeometry
import Q484.JointCrystal.ManyPairAxisFamilyResult
import Q484.JointCrystal.ManyPairMovingBase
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
theorem manyPairAxisActual {L F K : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field F] [NumberField F]
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [IsAlgClosed K]
    [Algebra L F] [Algebra L K] (σ : F →ₐ[L] K) (R : Subring K) [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] (ℓ : ℕ) [CharP (ResidueField (PowerSeries R)) ℓ]
    (mem : ∀ a : K, a ∈ R ↔ ‖a‖ ≤ 1)
    (hp : ℓ.Prime) (c d₀ : Option S → Fin 5 → R) (C D₀ : Option S → Fin 5 → L)
    (eqC : ∀ s, (σ.toRingHom.comp (algebraMap L F)) ∘ C s = R.subtype ∘ c s) (eqD : ∀ s, (σ.toRingHom.comp (algebraMap L F)) ∘ D₀ s = R.subtype ∘ d₀ s)
    [∀ s, ((jetModelFive (c s) (d₀ s)).map (Polynomial.evalRingHom 0)).IsElliptic]
    (count : ∀ s, ∀ n : ℕ, ¬ ℓ ∣ n → Nat.card {T :
      ((jetModelFive (C s) (D₀ s)).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom (σ.toRingHom.comp (algebraMap L F))))).toAffine.Point //
        n • T = 0} = n^2)
    (u : L) (hu : ‖(σ.toRingHom.comp (algebraMap L F)) u‖ < 1) (e : PowerSeries R →+* K) (ex : e PowerSeries.X = (σ.toRingHom.comp (algebraMap L F)) u)
    (es : ∀ s : PowerSeries R, HasSum (fun n : ℕ => R.subtype (PowerSeries.coeff n s) * ((σ.toRingHom.comp (algebraMap L F)) u)^n) (e s))
    (n : ℕ) [NeZero n] (hn : 0 < n) (prime : ¬ ℓ ∣ n) :
    let J₀ := fun s => jetModelFive (c s) (d₀ s)
    let J := fun s => jetModelFive (C s) (D₀ s)
    let A := fun s => (J s).c₄ * Polynomial.C (12:L)⁻¹
    let GD := fun s => (J s).c₆ * Polynomial.C (216:L)⁻¹
    let W := fun s => ((J s).map (Polynomial.evalRingHom u)).toAffine
    let W' := fun s => ((J s).map (Polynomial.evalRingHom 0)).toAffine
    let D := fun s => ((J₀ s).map (Polynomial.aeval (PowerSeries.X : PowerSeries R) : Polynomial R →ₐ[R] PowerSeries R).toRingHom).map (residue (PowerSeries R))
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
    ∃ t r : ∀ i, (ZMod n × ZMod n) ≃+ killedBy n (D i).toAffine.Point,
    let shift := manyPairAxisPerm h n t r
    ∀ y,
      (manyPairValid P (shift.symm y).toAdd ↔ manyPairValid P' y.toAdd) ∧
      (manyPairValid P' y.toAdd → manyPairAxisGeometry h (σ.toRingHom.comp (algebraMap L F)) A GD disc R.subtype σ.toRingHom e (a'v y.toAdd) (av (shift.symm y).toAdd)) := by
  intro J₀ J A GD W W' D disc iw iw' β β' P P' hy hy' τ M₁ data₁ φ₁ inj₁ compat₁ deg₁ β₁ q₁ hq₁ M₀ data₀ φ₀ inj₀ compat₀ deg₀ β₀ q₀ hq₀ av a'v
  obtain ⟨v₀,v₁,B₀,B₁,law₀,law₁,finish⟩ := manyPairMovingBase (d:=d) σ R ℓ mem hp c d₀ C D₀ eqC eqD count u hu e ex es n hn prime disc
  have card (i : Option S) : Nat.card {P : (D i).toAffine.Point // n • P = 0} = n^2 := by
    rw [← show Nat.card (killedBy n ((W' i).baseChange K).Point) = Nat.card {P : (D i).toAffine.Point // n • P = 0} from Nat.card_congr (v₀ i).toEquiv]
    have eq : ((J i).map (Polynomial.evalRingHom 0)).baseChange K = (J i).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom (σ.toRingHom.comp (algebraMap L F)))) := by
      ext1 <;> simp [J,jetModelFive,WeierstrassCurve.baseChange,WeierstrassCurve.map,σ.commutes]
    change Nat.card (killedBy n (((J i).map (Polynomial.evalRingHom 0)).baseChange K).toAffine.Point) = _
    rw [eq]
    exact count i n prime
  exact manyPairAxisFamilyResult h D W W' σ v₁ v₀ card β β' P P' hy hy' B₁ B₀ τ
    M₁ data₁ φ₁ inj₁ compat₁ deg₁ β₁ law₁ q₁ hq₁ M₀ data₀ φ₀ inj₀ compat₀ deg₀ β₀ law₀ q₀ hq₀
    (manyPairAxisGeometry h (σ.toRingHom.comp (algebraMap L F)) A GD disc R.subtype σ.toRingHom e)
    (finish σ.toRingHom)
#print axioms manyPairAxisActual
end
end Q484.JointCrystal.ManyNodeVectorModel
