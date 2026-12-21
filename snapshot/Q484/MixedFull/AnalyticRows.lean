import Q484.OneEquation.AnalyticWitness
import Q484.MixedFull.PositiveArithmeticFailure
import Q484.MixedFull.ZeroLGK
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
namespace Q484.Mixed
open Q484.Readout Q484.TangentBase MvPolynomial Q484.Main NormedSpace
attribute [local instance] VectorExtension.ambientTopology

open Q484.OneEquation Q484.Spectral Q484.Perimeter Q484.OnePlaceFull Q484.TraceNext Q484.CompareFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Corners Q484.Compression
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

def AnalyticRows {K L T : Type} [Field K] [NumberField K]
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
    [Nonempty (Fin d ⊕ T)] {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (ex : Y →+ fieldRows E.total ℂ) (basis : Module.Basis (Fin d) ℤ ex.ker)
    (co : Y ≃ₗ[ℂ] (Fin d → ℂ)) : Prop :=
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
      ∃ r : MvPolynomial (Fin d ⊕ T) ℚ, r ≠ 0 ∧
        MvPolynomial.aeval (Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)) r = 0 ∧
      (∀ z : T → ℤ, (∏ i, (M.2.toMul i : K) ^ z i) = 1 → z = 0) ∧
      AnalyticWitness (L := Ω) (p := p) E T (Fin d) M ex basis co C l hn logp hl r

theorem mixed_analytic_rows (refs : MixedArithmeticReferences) (cd : productKummerLower) {K L T : Type} [Field K] [NumberField K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [Fintype T]
    {A : AbelianVariety K} (E : VectorExtension A) [IsAlgClosed L]
    {Ω : Type} [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    (hi : ∃ i : K, i ^ 2 = -1)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (R : E.points) (dense : DenseRange (fun m : ℤ =>
      pointSupport A.variety (m • E.project (fieldSource K) R).toMul))
    {p : ℕ} [hp : Fact p.Prime] [CompleteSpace L]
    [NormedAlgebra ℚ_[p] L] [IsScalarTower ℚ ℚ_[p] L]
    {d : ℕ} (C : E.parameters (Fin d)) (good : E.goodParameters C)
    (l : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C l)
    (expA : (Fin d → L) → E.ambientPoints L)
    (he : ContinuousAt expA 0) (h0 : expA 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin d → L) × (Fin d → L)), expA (z.1 + z.2) = expA z.1 + expA z.2)
    (hder : HasFDerivAt (E.ambientCoord C ∘ expA) (ContinuousLinearMap.id L (Fin d → L)) 0)
    (han : AnalyticAt L (E.ambientCoord C ∘ expA) 0)
    (u : Kˣ) (hu : (u : K) = p) (a : T → Kˣ)
    (hind : independentModP u a) (logp : Kˣ →* Multiplicative L)
    (hl : NormalizedLog p (algebraMap K L) logp)
    (f : MvPolynomial (Fin d ⊕ T) ℚ) (hf : f ≠ 0)
    (hz : MvPolynomial.aeval (Sum.elim (l R) (fun i => (logp (a i)).toAdd)) f = 0)
    [Nonempty (Fin d ⊕ T)] {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (ex : Y →+ fieldRows E.total ℂ) (onto : Function.Surjective ex)
    (basis : Module.Basis (Fin d) ℤ ex.ker)
    (comparison : (ℂ ⊗[ℤ] ex.ker) ≃ₗ[ℂ] Y)
    (inc : ∀ x : ex.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : Y))
    (co : Y ≃ₗ[ℂ] (Fin d → ℂ))
    : AnalyticRows (Ω := Ω) (p := p) E R C l hn expA u a logp hl ex basis co := by
  letI : IsUltrametricDist L := (local_norm p L).1
  letI : IsGalois K Ω := { }
  letI : AlgebraicGeometry.IsIntegral A.variety.left := Q484.Projection.abelian_integral A
  intro W hw V hv
  obtain ⟨e,k,he',hk,v,M,hM,hden,hb,hi',hm,hw',hu',rows,r,hr,hz',hind',_,_,_,cut⟩ :=
    mixed_arithmetic_rows refs cd E (Ω := Ω) (refs.finiteFlat A) hi R dense C good l hn expA
      he h0 ha hder han u hu a hind logp hl f hf hz ex onto basis comparison inc co W hw V hv
  obtain ⟨i,hi⟩ := hi
  refine ⟨e,k,he',hk,v,M,hM,hden,hb,hi',hm,hw',hu',rows,r,hr,hz',hind',?_⟩
  exact analytic_witness E T (Fin d) (L := Ω) refs cd M hden ⊥ (Subgroup.zpowers u)
    (fun i => a i ^ e) (fun j => u ^ v j) hb hi' k hk hm ex onto basis co C l hn logp hl
    r hr hz' i hi flux seed cut

#print axioms mixed_analytic_rows
end Q484.Mixed
