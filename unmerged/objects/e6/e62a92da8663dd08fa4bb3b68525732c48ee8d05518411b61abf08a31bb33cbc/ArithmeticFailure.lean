import Q484.Mixed.ComparisonObstruction
import Q484.Main.UniversalLogarithm
import Q484.HeightGrid.OrbitUnramified
import Q484.MixedFull.Selected
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
namespace Q484.Mixed
open Q484.Readout Q484.TangentBase MvPolynomial Q484.Main NormedSpace
attribute [local instance] VectorExtension.ambientTopology

set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

open Q484.Division Q484.Scales Q484.Stopping Q484.Criterion Matrix
/-- CD, Theorem 17 and (7.1), with a multiplier chosen after the marking. -/
def productKummerLower : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Ω : Type) [Field Ω]
    [Algebra K Ω] [IsAlgClosure K Ω] (A : AbelianVariety K) (E : VectorExtension A)
    (T : Type) [Fintype T] (M : E.points × Additive (T → Kˣ)),
    ∃ c : ℕ, 0 < c ∧ SchemeRemond E T M c Ω

set_option maxHeartbeats 5500000 in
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
    let τ := (2 : ℂ) * Real.pi * Complex.I
    let power := max 2 r.totalDegree
    let m := Fintype.card (Fin n ⊕ T) * power
    let d := Fintype.card (Fin m → Letter (Fin n ⊕ T))
    let B := 100 * d * m
    ∃ (frame : (Fin n → ℂ) ≃ₗ[ℂ] V) (y : V) (w : T → ℂ)
      (anchor : Fin n ⊕ T → ℤ) (coeff : (Fin m → Letter (Fin n ⊕ T)) → ℚ) (j q : ℕ → ℕ),
    let expE := exp.comp frame.toLinearMap.toAddMonoidHom
    let u := Sum.elim (frame.symm y) (complexTorusFrame.symm w)
    let U := τ • period (T := T) (periodMatrix frame t)⁻¹ τ⁻¹
    let v := Sum.elim (t y) w
    let δ := 1 / (B : ℝ)
    2 ≤ m ∧ 0 < B ∧ τ ≠ 0 ∧
    (∀ z : Fin n → ℂ, expE z = 0 ↔ ∀ i, ∃ n : ℤ, z i = n) ∧
    (∀ i, frame (Pi.single i 1) = (basis i : V)) ∧
    complexProductExp expE u =
      vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ) (vectorMarked E T M) ∧
    IsUnit U.det ∧
    periodComparison (period (periodMatrix frame t) τ) v (τ, -(U *ᵥ v), U) =
      (τ, 0, τ • (1 : Matrix (Fin n ⊕ T) (Fin n ⊕ T) ℂ)) ∧
    aeval (fun i => (anchor i : ℂ)) r ≠ 0 ∧
    (∀ x, continuousRationalFunctional ℂ coeff (sample m τ U x) = U.det ^ power * aeval x r) ∧
    Tendsto (fun r => stageSize d (level B d r) (j r)) atTop atTop ∧
    Tendsto (fun r => degree B r (j r)) atTop atTop ∧
    (∀ᶠ r in atTop, SelectedAt m τ U v p B d r (j r) (q r)) ∧
    MarkedMixedCut (L := Ω) E T (Fin n) M expE u m p B d τ U v j q δ r anchor (aeval (Sum.elim (l M.1) (fun i => (g (M.2.toMul i)).toAdd)) r) coeff := by
  run_tac do dbg_trace "LP_TACTIC 101"
  obtain ⟨Ω,fΩ,cΩ,acΩ,algΩ,p,hp,L,fL,cL,nL,cpL,acL,aL,K,fK,nK,aK,acK,bK,tK,
    σ,τ,tC,A,E,n,T,tF,ne,c,l,R,u,a,g,dense,hi,hu,hgu,hc,hgc,hl,hd,hp',ha,hg,periods,
    exp,basis,comparison,t,onto,hexp,inc,ht,hev,expA,he,h0,add,hder,han,choose⟩ :=
      mixed_comparison_failure refs.periods failure
  run_tac do dbg_trace "LP_TACTIC 105"
  refine ⟨Ω,fΩ,cΩ,acΩ,algΩ,p,hp,L,fL,cL,nL,cpL,acL,aL,K,fK,nK,aK,acK,bK,tK,
    σ,τ,tC,A,E,n,T,tF,ne,c,l,R,u,a,g,dense,hi,hu,hgu,hc,hgc,hl,hd,hp',ha,hg,periods,
    exp,basis,comparison,t,onto,hexp,inc,ht,hev,expA,he,h0,add,hder,han,?_⟩
  run_tac do dbg_trace "LP_TACTIC 108"
  letI : IsGalois K Ω := { }
  run_tac do dbg_trace "LP_TACTIC 109"
  obtain ⟨S,hS,allP⟩ := milneMarkedField_of_normalization Ω A (refs.model A) (refs.normalization Ω A)
  run_tac do dbg_trace "LP_TACTIC 110"
  intro W hW U hU
  run_tac do dbg_trace "LP_TACTIC 111"
  obtain ⟨e,k,he',hk,v,M,hM,hden,hb,hi',hm,hw,hu',rows,r,hr,hz,selected⟩ :=
    choose (refs.finiteFlat A) W hW U hU
  run_tac do dbg_trace "LP_TACTIC 113"
  obtain ⟨c₀,hc₀,remond⟩ := cd K Ω A E T M
  run_tac do dbg_trace "LP_TACTIC 114"
  refine ⟨e,k,he',hk,v,M,hM,hden,hb,hi',hm,hw,hu',rows,r,hr,hz,?_,c₀,hc₀,remond,?_⟩
  · rw [hm]
    exact normalized_characters ⊥ (Subgroup.zpowers u) (fun i => a i ^ e) (fun i => u ^ v i)
      hb hi' k hk
  · have sel := selected S hS (allP _) (Q484.Height.orbit_all_different_bound K) c₀ hc₀ remond
    exact selected_mixed_cut (L := Ω) E T (Fin n) M exp basis t r p _ hz sel

#print axioms mixed_arithmetic_failure
end Q484.Mixed
