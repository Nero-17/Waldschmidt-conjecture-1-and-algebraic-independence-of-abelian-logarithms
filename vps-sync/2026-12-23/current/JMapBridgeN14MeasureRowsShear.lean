import Q484.QuantFull.MeasureRows
import N14ActualCDShearRows
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
namespace Q484.Mixed
open Q484.QuantTheta Q484.Division Q484.Readout Q484.TangentBase MvPolynomial Q484.Main NormedSpace
attribute [local instance] VectorExtension.ambientTopology

open Q484.OneEquation Q484.Spectral Q484.Perimeter Q484.OnePlaceFull Q484.TraceNext Q484.CompareFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Corners Q484.Compression
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

-- N14 → N15: at the mixedMeasureRows call site, discharge rows with the
-- original measureRows proof and supply milne and integrality from A.
-- No separate productKummerLower input is needed for this step.
theorem n14MeasureRowsShear {K L T : Type} [Field K] [NumberField K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [Fintype T]
    {A : AbelianVariety K} (E : VectorExtension A)
    {Ω : Type} [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    (R : E.points) {p : ℕ} [hp : Fact p.Prime] [CompleteSpace L] [IsAlgClosed L]
    [NormedAlgebra ℚ_[p] L] [IsScalarTower ℚ ℚ_[p] L]
    {d : ℕ} (C : E.parameters (Fin d))
    (l : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C l)
    (expA : (Fin d → L) → E.ambientPoints L)
    (u : Kˣ) (a : T → Kˣ) (logp : Kˣ →* Multiplicative L)
    (hl : NormalizedLog p (algebraMap K L) logp)
    (r₀ : ℕ) (D₀ : ℝ)
    [AlgebraicGeometry.IsIntegral A.variety.left] (milne : A.MilneFiniteFlat)
    (rows : measureRows (Ω := Ω) (p := p) E R C l hn expA u a logp hl r₀ D₀) :
    letI : IsUltrametricDist L := (local_norm p L).1
    ∀ W ∈ 𝓝 (0 : Fin d → L), ∀ V ∈ 𝓝 (0 : L),
    ∃ e k : ℕ, 0 < e ∧ 0 < k ∧ ∃ v : T → ℤ,
    ∃ M : E.points × Additive (T → Kˣ),
      M.1 = (e * k) • R ∧
      DenseRange (fun n : ℤ => pointSupport A.variety
        (n • E.project (fieldSource K) M.1).toMul) ∧
      (∀ i, u ^ v i ∈ Subgroup.zpowers u) ∧
      (∀ m : T → ℤ, (∏ i, (a i ^ e) ^ m i) ∈ (⊥ : Subgroup Kˣ) ⊔ Subgroup.zpowers u → m = 0) ∧
      M.2.toMul = (fun i => (a i ^ e / u ^ v i) ^ k) ∧
      (∀ t : L, ‖t‖ ≤ 1 → t • l M.1 ∈ W) ∧
      (∀ i, (logp (M.2.toMul i)).toAdd ∈ V) ∧
      (∀ N : ℕ, ¬ p ∣ N → ∃ z : vectorPoints E T L,
        N • z = vectorMarked E T M ∧ ∀ j : ℕ,
        (j • z).1 = expA (((j : L) / (N : L)) • l M.1) ∧
        ∀ i, ((j • z).2.toMul i : L) =
          exp (((j : L) / (N : L)) * (logp (M.2.toMul i)).toAdd)) ∧
      AlgebraicIndependent ℚ (Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)) ∧
      (¬ IntegralMeasure (Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)) r₀ D₀) ∧
      (∀ z : T → ℤ, (∏ i, (M.2.toMul i : K) ^ z i) = 1 → z = 0) ∧
      (∃ c₀ : ℕ, 0 < c₀ ∧ SchemeRemond E T M c₀ Ω) ∧
    ∃ c : ℕ, 0 < c ∧
      ∀ (N : ℕ) [NeZero N] (ℓ : ℕ), ℓ.Prime → ∀ hd : ℓ ∣ N, ¬ ℓ ∣ c →
      ∀ q : productPoints A T Ω,
        N • q = extendMarked A T (E.project (fieldSource K) M.1, M.2) →
      ∀ (J : Type) (label : (J → ZMod N) →+ productPoints A T Ω) (u₀ : J → ZMod ℓ),
      ∃ σ : Ω ≃ₐ[K] Ω, ∃ v₀ : J → ZMod N,
        (fun i => ZMod.castHom hd (ZMod ℓ) (v₀ i)) = u₀ ∧
        (∀ (j : ℕ) (w : J → ZMod N) (S : J → J → ZMod N),
          act A T σ (j • q + label w) = j • q + label (w + j • v₀) ∧
          ∀ i, act A T σ (label (S i)) = label (S i)) ∧
        (Nonempty T → ∀ ζ : Ωˣ, ζ ^ N = 1 → σ (ζ : Ω) = (ζ : Ω)) ∧
        (IsEmpty T → ∀ w, (label w).2 = 0) := by
  letI : IsUltrametricDist L := (local_norm p L).1
  refine fun W hw V hv => ?_
  obtain ⟨e,k,he,hk,v,M,hM,dense,hu,hind,units,near,logs,division,ai,failM,chars,remond⟩ :=
    rows W hw V hv
  refine ⟨e,k,he,hk,v,M,hM,dense,hu,hind,units,near,logs,division,ai,failM,chars,remond,?_⟩
  have cdOne : ∃ c : ℕ, 0 < c ∧ SchemeRemond E T ((1 : ℕ) • M.1, (1 : ℕ) • M.2) c Ω := by
    simpa only [one_smul] using remond
  simpa only [one_smul] using
    (n14ActualCDShearRows E milne M dense u a v e k hk hu hind units 1 Nat.one_pos cdOne)

#print axioms n14MeasureRowsShear
end Q484.Mixed
