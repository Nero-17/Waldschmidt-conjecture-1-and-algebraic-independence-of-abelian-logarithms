import Q484.ReceivingFull.PresentedFields
open Q484.Signed Q484.OneEquation NumberField IsDedekindDomain
open Q484.QuantTheta
open NormedSpace
open Q484.Projection.ProjectiveChart
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.ReceivingFull Q484.ChartPhysical Q484.Stopping Q484.FourierCut
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth MvPolynomial
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false


open Q484.Mixed Q484.General

open Q484.Projection Q484.AddChange Filter Topology
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology

open scoped TensorProduct
open Q484.Perimeter Q484.Spectral

def PresentedFailure : Prop :=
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
      0 < n ∧ Dense {z : L | IsAlgebraic ℚ_[p] z} ∧ (∃ i : K, i^2 = -1) ∧
      E.universal ∧ (baseChangeExtension Ω E).universal ∧ (∃ hc : E.goodParameters c,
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
        PresentedWitness (Ω := Ω) (p := p) E R c l hl expA u a g hg exp basis t hc)

theorem mixed_presented_failure_projective (refs : MixedArithmeticReferences) (cd : productKummerLower) (lgk : LGKTheoremOne)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (projective : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), ProjectiveEmbedding A)
    (dimension : ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
      [Algebra.IsAlgebraic ℚ Ω] (A : AbelianVariety Ω), Q484.Rank.BostDimension A)
    (torsion : ∀ (K : Type) [Field K] [NumberField K] (L : Type) [Field L]
      [CharZero L] [IsAlgClosed L], powerTorsionSource K L)
    (cor : corpetModel) (failure : ¬ allPlacesMixedLogarithm) : PresentedFailure := by
  classical
  unfold PresentedFailure
  refine Exists.imp ?_ (mixed_analytic_failure refs cd lgk flux seed failure)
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
  rintro ⟨hn,dense,hi,hu,hgu,hc,hgc,hl,hd,hp',ha,hg,periods,hrows⟩
  obtain ⟨ex,basis,comparison,t,onto,hexp,inc,ht,hev,e,he,h0,add,hder,han,rows⟩ := hrows
  refine ⟨hn,dense,hi,hu,hgu,hc,hgc,hl,hd,hp',ha,hg,periods,
    ex,basis,comparison,t,onto,hexp,inc,ht,hev,e,he,h0,add,hder,han,?_⟩
  exact presented_failure_fields (p:=p) (Ω:=Ω) E R c l hl e u a g hg ex basis t rows hc
    he h0 add hder (han c) (projective A) hd cor dense hexp hgu hgc (refs.finiteFlat A)
    (dimension _) (torsion K L) hn

theorem mixed_presented_failure (refs : MixedArithmeticReferences) (cd : productKummerLower) (lgk : LGKTheoremOne)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (height : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), SymmetricHeight A)
    (dimension : ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
      [Algebra.IsAlgebraic ℚ Ω] (A : AbelianVariety Ω), Q484.Rank.BostDimension A)
    (torsion : ∀ (K : Type) [Field K] [NumberField K] (L : Type) [Field L]
      [CharZero L] [IsAlgClosed L], powerTorsionSource K L)
    (cor : corpetModel) (failure : ¬ allPlacesMixedLogarithm) : PresentedFailure :=
  mixed_presented_failure_projective refs cd lgk flux seed (fun A => (height A).projective)
    dimension torsion cor failure

#print axioms mixed_presented_failure_projective
#print axioms mixed_presented_failure
end Q484.ReceivingFull
