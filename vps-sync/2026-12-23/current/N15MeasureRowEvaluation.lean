import N15ActualMarkedEK
import Q484.QuantFull.MeasureRows
import Q484.Mixed.NormalizedLog

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
namespace Q484.N15
open Q484.Mixed
open Q484.QuantTheta Q484.Division Q484.Readout Q484.TangentBase MvPolynomial Q484.Main NormedSpace
attribute [local instance] VectorExtension.ambientTopology

open Q484.OneEquation Q484.Spectral Q484.Perimeter Q484.OnePlaceFull Q484.TraceNext Q484.CompareFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Corners Q484.Compression
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

theorem n15MeasureRowEvaluation {K L T : Type} [Field K] [NumberField K]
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
    (r₀ : ℕ) (D₀ : ℝ) (hu : (u : K) = p)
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
      (∀ i, logp (M.2.toMul i) = (logp (a i)) ^ (e*k)) ∧
      ∀ (r : ℕ) (f : MvPolynomial (Fin d ⊕ T) ℤ), f ≠ 0 → f.totalDegree ≤ r →
      ∀ (H D : ℝ), 2 ≤ H → (∀ m, |(f.coeff m : ℝ)| ≤ H) → 0 < D →
      let c := e*k
      let z := Sum.elim (l R) (fun i => (logp (a i)).toAdd)
      let marked := Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)
      let P := clearMarked c r f
      0 < c ∧ marked = (fun i => (c : L) * z i) ∧
      P.support = f.support ∧ P ≠ 0 ∧ P.totalDegree = f.totalDegree ∧ P.totalDegree ≤ r ∧
      MvPolynomial.eval marked (MvPolynomial.map (algebraMap ℤ L) P) =
        (c : L)^r * MvPolynomial.eval z (MvPolynomial.map (algebraMap ℤ L) f) ∧
      (∀ m, |(P.coeff m : ℝ)| ≤ (c : ℝ)^r * H) ∧
      Real.log ((c : ℝ)^r * H) ^ D ≤
        (1 + r * Real.log c / Real.log 2) ^ D * Real.log H ^ D := by
  letI : IsUltrametricDist L := (local_norm p L).1
  intro W hw V hv
  obtain ⟨e,k,he,hk,v,M,hM,dense,powers,indep,torus,small,nearby,divisions,ai,
    failure,free,remond⟩ := rows W hw V hv
  have scaled (i : T) : logp (M.2.toMul i) = (logp (a i)) ^ (e*k) := by
    rw [torus]
    change logp ((a i ^ e / u ^ v i) ^ k) = _
    rw [map_pow, map_div, map_pow, map_zpow, hl.kill u hu, one_zpow, div_one, pow_mul]
  refine ⟨e,k,he,hk,v,M,hM,dense,powers,indep,torus,small,nearby,divisions,ai,
    failure,free,remond,scaled,?_⟩
  intro r f hf hr H D hH hcoeff hD
  exact n15ActualMarkedEK l logp (R := R) (a := a) (M := M) he hk hM scaled
    f hf hr hH hcoeff hD

#print axioms n15MeasureRowEvaluation
end Q484.N15
