import Q484.ZeroReceive.Fields
import Q484.QuantFull.MeasureScaling
import Q484.MixedFull.AnalyticFailure
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
namespace Q484.QuantTheta
open Q484.Readout Q484.TangentBase MvPolynomial Q484.Main NormedSpace Q484.Mixed Q484.Quant
attribute [local instance] VectorExtension.ambientTopology
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

open Q484.ReceivingFull Q484.Projection Q484.Local Q484.Division Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false
theorem mixedMeasurePresentedAll (refs : MixedArithmeticReferences) (main : allPlacesMixedLogarithm)
    (cd : productKummerLower)
    (projective : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), ProjectiveEmbedding A)
    (dimension : ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
      [Algebra.IsAlgebraic ℚ Ω] (A : AbelianVariety Ω), Q484.Rank.BostDimension A)
    (torsion : ∀ (K : Type) [Field K] [NumberField K] (L : Type) [Field L]
      [CharZero L] [IsAlgClosed L], powerTorsionSource K L)
    (cor : corpetModel)
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ Ω]
    {L : Type} [NontriviallyNormedField L] [CharZero L]
    {p : ℕ} [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    [Algebra Ω L] (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {B : AbelianVariety Ω} {U : VectorExtension B} (hu : U.universal)
    {n : ℕ} {C : U.parameters (Fin n)} (hc : U.goodParameters C)
    {log : U.points →+ (Fin n → L)} (hl : U.normalizedLog p C log)
    {x : U.points} (hd : B.cyclicDense (U.project (fieldSource Ω) x))
    {T : Type} [Fintype T] {w : Ωˣ} (hw : (w : Ω) = p)
    {b : T → Ωˣ} (hb : independentModP w b)
    {f : Ωˣ →* Multiplicative L} (hf : NormalizedLog p (algebraMap Ω L) f)
    {r : ℕ} {D : ℝ}
    (hn : 0 < n + Fintype.card T) (hD : 0 < D)
    (failure : ¬ IntegralMeasure (Sum.elim (log x) (fun i => (f (b i)).toAdd)) r D) :
    letI : Nonempty (Fin n ⊕ T) := Fintype.card_pos_iff.mp (by simpa only [Fintype.card_sum, Fintype.card_fin] using hn)
    ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (_ : Algebra K Ω) (_ : IsAlgClosure K Ω) (_ : Algebra K L)
      (_ : IsScalarTower K Ω L) (_ : Algebra K ℂ) (_ : Algebra Ω ℂ)
      (_ : IsScalarTower K Ω ℂ) (A : AbelianVariety K) (E : VectorExtension A)
      (c : E.parameters (Fin n)) (l : E.points →+ (Fin n → L)) (R : E.points)
      (u : Kˣ) (a : T → Kˣ) (g : Kˣ →* Multiplicative L),
      (∃ i : K, i^2 = -1) ∧
      E.universal ∧ (baseChangeExtension Ω E).universal ∧ ∃ good : E.goodParameters c,
      (baseChangeExtension Ω E).goodParameters (changeChart Ω c) ∧
      ∃ hl : E.normalizedLog p c l,
      DenseRange (fun m : ℤ => pointSupport A.variety (m • E.project (fieldSource K) R).toMul) ∧
      (u : K) = p ∧ independentModP u a ∧ ∃ hg : NormalizedLog p (algebraMap K L) g,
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
        let x₀ := Sum.elim (l R) (fun i => (g (a i)).toAdd)
        x₀ = Sum.elim (log x) (fun i => (f (b i)).toAdd) ∧
        AlgebraicIndependent ℚ x₀ ∧ ¬ IntegralMeasure x₀ r D ∧
        MeasurePresentedWitness r D (Ω := Ω) (p := p) E R c l hl expA u a g hg exp basis t good := by
  classical
  letI : Nonempty (Fin n ⊕ T) := Fintype.card_pos_iff.mp (by simpa only [Fintype.card_sum, Fintype.card_fin] using hn)
  obtain ⟨K,fK,nK,aK,acK,bK,tK,σ,τ,tC,A,E,c,l,R,u,a,g,hi,hU,hU',good,hC',hlog,hdy,hp',ha,hg,
    periods,ex,basis,comparison,co,onto,hexp,inc,ht,hev,e,he,h0,add,hder,han,eqn,ind,bad⟩ :=
    mixedMeasureDescent refs main dense hu hc hl hd hw hb hf failure
  refine ⟨K,fK,nK,aK,acK,bK,tK,σ,τ,tC,A,E,c,l,R,u,a,g,hi,hU,hU',good,hC',hlog,hdy,hp',ha,hg,
    periods,ex,basis,comparison,co,onto,hexp,inc,ht,hev,e,he,h0,add,hder,han,eqn,ind,bad,?_⟩
  have rows := mixedMeasureRows cd E (refs.finiteFlat A) R hdy c good l hlog e he h0 add hder (han c)
    u hp' a ha g hg hD ind bad (Ω := Ω)
  exact measurePresentedFieldsAll (p:=p) (Ω:=Ω) E R c l hlog e u a g hg ex basis co rows good
    he h0 add hder (han c) (projective A) hdy cor dense hexp hU' hC' (refs.finiteFlat A)
    (dimension _) (torsion K L)

#print axioms mixedMeasurePresentedAll
end Q484.QuantTheta
