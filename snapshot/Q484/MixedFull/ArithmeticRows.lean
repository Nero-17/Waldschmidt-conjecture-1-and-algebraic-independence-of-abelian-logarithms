import Q484.Mixed.ComparisonObstruction
import Q484.Main.UniversalLogarithm
import Q484.HeightGrid.OrbitUnramified
import Q484.MixedFull.ArithmeticCut
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
namespace Q484.Mixed
open Q484.Readout Q484.TangentBase MvPolynomial Q484.Main NormedSpace
attribute [local instance] VectorExtension.ambientTopology

set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

open Q484.Upper Q484.Division Q484.Scales Q484.Stopping Q484.Criterion Matrix
structure MixedArithmeticReferences : Prop where
  periods : bostPeriodComparison
  finiteFlat : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), A.MilneFiniteFlat
  model : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), milneGoodModel A
  normalization : ∀ {K : Type} [Field K] [NumberField K] (Ω : Type) [Field Ω] [CharZero Ω]
    [Algebra K Ω] [IsAlgClosure K Ω] [IsAlgClosed Ω] [IsGalois K Ω]
    (A : AbelianVariety K), milneNormalization Ω A

def arithmeticReferences (refs : LogarithmReferences) : MixedArithmeticReferences where
  periods := refs.periods
  finiteFlat := refs.finiteFlat
  model := refs.model
  normalization := refs.normalization

/-- CD, Theorem 17 and (7.1), with a multiplier chosen after the marking. -/
def productKummerLower : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Ω : Type) [Field Ω]
    [Algebra K Ω] [IsAlgClosure K Ω] (A : AbelianVariety K) (E : VectorExtension A)
    (T : Type) [Fintype T] (M : E.points × Additive (T → Kˣ)),
    ∃ c : ℕ, 0 < c ∧ SchemeRemond E T M c Ω

set_option maxHeartbeats 1400000 in
theorem mixed_arithmetic_rows (refs : MixedArithmeticReferences) (cd : productKummerLower) {K L T : Type} [Field K] [NumberField K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [Fintype T]
    {A : AbelianVariety K} (E : VectorExtension A) (milne : A.MilneFiniteFlat)
    {Ω : Type} [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    (hi : ∃ i : K, i ^ 2 = -1)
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
    (W : Set (Fin d → L)) (hw : W ∈ 𝓝 0) (V : Set L) (hv : V ∈ 𝓝 0) :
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
      ∃ c₀ : ℕ, 0 < c₀ ∧ SchemeRemond E T M c₀ Ω ∧
      ArithmeticCut (L := Ω) E T (Fin d) M ex basis co r p
        (MvPolynomial.aeval (Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)) r) := by
  letI : IsGalois K Ω := { }
  obtain ⟨S,hS,allP⟩ := milneMarkedField_of_normalization Ω A (refs.model A) (refs.normalization Ω A)
  obtain ⟨e,k,he',hk,v,M,hM,hden,hb,hi',hm,hw,hu',rows,r,hr,hz',selected⟩ :=
    comparison_rows E (Ω := Ω) milne hi R dense C good l hn expA he h0 ha hder han
      u hu a hind logp hl f hf hz ex onto basis comparison inc co W hw V hv
  obtain ⟨c₀,hc₀,remond⟩ := cd K Ω A E T M
  refine ⟨e,k,he',hk,v,M,hM,hden,hb,hi',hm,hw,hu',rows,r,hr,hz',?_,c₀,hc₀,remond,?_⟩
  · rw [hm]
    exact normalized_characters ⊥ (Subgroup.zpowers u) (fun i => a i ^ e) (fun i => u ^ v i)
      hb hi' k hk
  · have sel := selected S hS (allP _) (Q484.Height.orbit_all_different_bound K) c₀ hc₀ remond
    exact cut_of_selection (L := Ω) E T (Fin d) M ex basis co r p _ hz' sel

#print axioms mixed_arithmetic_rows
end Q484.Mixed
