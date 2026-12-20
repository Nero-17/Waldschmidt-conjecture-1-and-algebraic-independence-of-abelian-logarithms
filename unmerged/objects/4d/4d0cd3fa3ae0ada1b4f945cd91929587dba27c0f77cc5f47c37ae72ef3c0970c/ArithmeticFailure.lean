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
/-- CD, Theorem 17 and (7.1), with a multiplier chosen after the marking. -/
def productKummerLower : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Ω : Type) [Field Ω]
    [Algebra K Ω] [IsAlgClosure K Ω] (A : AbelianVariety K) (E : VectorExtension A)
    (T : Type) [Fintype T] (M : E.points × Additive (T → Kˣ)),
    ∃ c : ℕ, 0 < c ∧ SchemeRemond E T M c Ω

set_option maxHeartbeats 1600000 in
theorem mixed_arithmetic_failure (refs : LogarithmReferences) (cd : productKummerLower)
    (failure : ¬ allPlacesMixedLogarithm) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω)
      (_ : Algebra.IsAlgebraic ℚ Ω) (p : ℕ) (_ : Fact p.Prime)
      (L : Type) (_ : NontriviallyNormedField L) (_ : CharZero L)
      (_ : NormedAlgebra ℚ_[p] L) (_ : CompleteSpace L) (_ : IsAlgClosed L)
      (_ : Algebra Ω L) (K : Type) (_ : Field K) (_ : NumberField K)
      (_ : Algebra K Ω) (_ : IsAlgClosure K Ω) (_ : Algebra K L)
      (_ : IsScalarTower K Ω L) (_ : Algebra K ℂ) (_ : Algebra Ω ℂ)
      (_ : IsScalarTower K Ω ℂ) (A : AbelianVariety K) (E : VectorExtension A)
      (n : ℕ) (T : Type) (_ : Fintype T) (_ : Nonempty (Fin n ⊕ T)) (c : E.parameters (Fin n))
      (l : E.points →+ (Fin n → L)) (R : E.points) (u : Kˣ) (a : T → Kˣ)
      (g : Kˣ →* Multiplicative L),
      Dense {z : L | IsAlgebraic ℚ_[p] z} ∧ (∃ i : K, i^2 = -1) ∧
      E.universal ∧ (baseChangeExtension Ω E).universal ∧ E.goodParameters c ∧
      (baseChangeExtension Ω E).goodParameters (changeChart Ω c) ∧
      E.normalizedLog p c l ∧
      DenseRange (fun m : ℤ => pointSupport A.variety (m • E.project (fieldSource K) R).toMul) ∧
      (u : K) = p ∧ independentModP u a ∧ NormalizedLog p (algebraMap K L) g ∧
      (∀ [Algebra K ℂ], bostPeriods E) ∧
    let V := lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)
    ∃ (exp : V →+ fieldRows E.total ℂ) (basis : Module.Basis (Fin n) ℤ exp.ker)
      (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)),
      Function.Surjective exp ∧ Q484.Arch.complexExponential E exp ∧
      (∀ x : exp.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : V)) ∧
      (∀ x, t x = chartDerivative (baseChart ℂ c) x) ∧
      (∀ i j, Lie.eval _ _ (t.symm (Pi.single i 1)) ((baseChart ℂ c).germ j) =
        if j = i then 1 else 0) ∧
      ∃ expA : (Fin n → L) → E.ambientPoints L, ContinuousAt expA 0 ∧ expA 0 = 0 ∧
        (∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), expA (z.1 + z.2) = expA z.1 + expA z.2) ∧
        HasFDerivAt (E.ambientCoord c ∘ expA) (ContinuousLinearMap.id L (Fin n → L)) 0 ∧
        (∀ {b : ℕ} (D : E.parameters (Fin b)), AnalyticAt L (E.ambientCoord D ∘ expA) 0) ∧
        ∀ W ∈ 𝓝 (0 : Fin n → L), ∀ U ∈ 𝓝 (0 : L),
    ∃ e k : ℕ, 0 < e ∧ 0 < k ∧ ∃ v : T → ℤ,
    ∃ M : E.points × Additive (T → Kˣ),
      M.1 = (e * k) • R ∧
      DenseRange (fun n : ℤ => pointSupport A.variety
        (n • E.project (fieldSource K) M.1).toMul) ∧
      (∀ i, u ^ v i ∈ Subgroup.zpowers u) ∧
      (∀ m : T → ℤ, (∏ i, (a i ^ e) ^ m i) ∈ (⊥ : Subgroup Kˣ) ⊔ Subgroup.zpowers u → m = 0) ∧
      M.2.toMul = (fun i => (a i ^ e / u ^ v i) ^ k) ∧
      (∀ t : L, ‖t‖ ≤ 1 → t • l M.1 ∈ W) ∧
      (∀ i, (g (M.2.toMul i)).toAdd ∈ U) ∧
      (∀ N : ℕ, ¬ p ∣ N → ∃ z : vectorPoints E T L,
        N • z = vectorMarked E T M ∧ ∀ j : ℕ,
        (j • z).1 = expA (((j : L) / (N : L)) • l M.1) ∧
        ∀ i, ((j • z).2.toMul i : L) =
          NormedSpace.exp (((j : L) / (N : L)) * (g (M.2.toMul i)).toAdd)) ∧
      ∃ r : MvPolynomial (Fin n ⊕ T) ℚ, r ≠ 0 ∧
        MvPolynomial.aeval (Sum.elim (l M.1) (fun i => (g (M.2.toMul i)).toAdd)) r = 0 ∧
      (∀ z : T → ℤ, (∏ i, (M.2.toMul i : K) ^ z i) = 1 → z = 0) ∧
      ∃ c₀ : ℕ, 0 < c₀ ∧ SchemeRemond E T M c₀ Ω ∧
      ArithmeticCut (L := Ω) E T (Fin n) M exp basis t r p
        (MvPolynomial.aeval (Sum.elim (l M.1) (fun i => (g (M.2.toMul i)).toAdd)) r) := by
  classical
  refine Exists.imp ?_ (mixed_comparison_failure refs.periods failure)
  intro Ω
  apply Exists.imp
  intro fΩ
  apply Exists.imp
  intro cΩ
  apply Exists.imp
  intro acΩ
  apply Exists.imp
  intro algΩ
  apply Exists.imp
  intro p
  apply Exists.imp
  intro hp
  apply Exists.imp
  intro L
  apply Exists.imp
  intro fL
  apply Exists.imp
  intro cL
  apply Exists.imp
  intro nL
  apply Exists.imp
  intro cpL
  apply Exists.imp
  intro acL
  apply Exists.imp
  intro aL
  apply Exists.imp
  intro K
  apply Exists.imp
  intro fK
  apply Exists.imp
  intro nK
  apply Exists.imp
  intro aK
  apply Exists.imp
  intro acK
  apply Exists.imp
  intro bK
  apply Exists.imp
  intro tK
  apply Exists.imp
  intro σ
  apply Exists.imp
  intro τ
  apply Exists.imp
  intro tC
  apply Exists.imp
  intro A
  apply Exists.imp
  intro E
  apply Exists.imp
  intro n
  apply Exists.imp
  intro T
  apply Exists.imp
  intro tF
  apply Exists.imp
  intro ne
  apply Exists.imp
  intro c
  apply Exists.imp
  intro l
  apply Exists.imp
  intro R
  apply Exists.imp
  intro u
  apply Exists.imp
  intro a
  apply Exists.imp
  intro g
  apply And.imp_right
  apply And.imp_right
  apply And.imp_right
  apply And.imp_right
  apply And.imp_right
  apply And.imp_right
  apply And.imp_right
  apply And.imp_right
  apply And.imp_right
  apply And.imp_right
  apply And.imp_right
  apply And.imp_right
  apply Exists.imp
  intro exp
  apply Exists.imp
  intro basis
  apply Exists.imp
  intro comparison
  apply Exists.imp
  intro t
  apply And.imp_right
  apply And.imp_right
  apply And.imp_right
  apply And.imp_right
  apply And.imp_right
  apply Exists.imp
  intro expA
  apply And.imp_right
  apply And.imp_right
  apply And.imp_right
  apply And.imp_right
  apply And.imp_right
  intro choose
  letI : IsGalois K Ω := { }
  obtain ⟨S,hS,allP⟩ := milneMarkedField_of_normalization Ω A (refs.model A) (refs.normalization Ω A)
  intro W hW U hU
  obtain ⟨e,k,he',hk,v,M,hM,hden,hb,hi',hm,hw,hu',rows,r,hr,hz,selected⟩ :=
    choose (refs.finiteFlat A) W hW U hU
  obtain ⟨c₀,hc₀,remond⟩ := cd K Ω A E T M
  refine ⟨e,k,he',hk,v,M,hM,hden,hb,hi',hm,hw,hu',rows,r,hr,hz,?_,c₀,hc₀,remond,?_⟩
  · simp only [hm]
    exact normalized_characters ⊥ (Subgroup.zpowers u) (fun i => a i ^ e) (fun i => u ^ v i)
      hb hi' k hk
  · have sel := selected S hS (allP _) (Q484.Height.orbit_all_different_bound K) c₀ hc₀ remond
    exact cut_of_selection (L := Ω) E T (Fin n) M exp basis t r p _ hz sel

#print axioms mixed_arithmetic_failure
end Q484.Mixed
