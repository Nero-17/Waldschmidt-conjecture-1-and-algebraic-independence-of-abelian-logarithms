import JExampleReverseActual
open Q484.Spectral Q484.Tensor Q484.Crystal.NeroFirstCopy Q484.OneEquation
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


open Q484.Mixed Q484.General Q484.Upper Q484.Scales Q484.Criterion

open Q484.Projection Q484.AddChange Filter Topology
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology

open scoped TensorProduct
open Q484.Perimeter Q484.Spectral

set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
open Q484.Unnumbered Q484.Rank Matrix
theorem exampleEllipticLine78 (periods : bostPeriodComparison) (finiteFlat : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), A.MilneFiniteFlat) (model : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), milneGoodModel A) (  normalization : ∀ {K : Type} [Field K] [NumberField K] (Ω : Type) [Field Ω] [CharZero Ω]
    [Algebra K Ω] [IsAlgClosure K Ω] [IsAlgClosed Ω] [IsGalois K Ω]
    (A : AbelianVariety K), milneNormalization Ω A)
    (cd :   ∀ (K : Type) [Field K] [NumberField K] (Ω : Type) [Field Ω]
    [Algebra K Ω] [IsAlgClosure K Ω] (A : AbelianVariety K) (E : VectorExtension A)
    (T : Type) [Fintype T] (M : E.points × Additive (T → Kˣ)),
    ∃ c : ℕ, 0 < c ∧ SchemeRemond E T M c Ω)
    (lgk :   ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∃ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f ∧
      ∀ (T : Type) [Fintype T] (a : T → Kˣ),
      LinearIndependent ℚ (fun i => (f (a i)).toAdd) →
      AlgebraicIndependent K (fun i => (f (a i)).toAdd))
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : sjATG71N7 n6CompleteTargets) (flat : atgComplexFlat25)
    (height : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), SymmetricHeight A)
    (dimension : ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
      [Algebra.IsAlgebraic ℚ Ω] (A : AbelianVariety Ω), Q484.Rank.BostDimension A)
    (torsion : ∀ (K : Type) [Field K] [NumberField K] (L : Type) [Field L]
      [CharZero L] [IsAlgClosed L], powerTorsionSource K L)
    (cor : corpetModel)
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)
    (fw : ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
      (E : VectorExtension A) {r : ℕ} (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb]
      (i : Fin r) (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i)), Q484.ChartFull.characterSection84 E emb i q) 
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (emb : K →+* PadicComplex p)
    {A : AbelianVariety K} {E : VectorExtension A} (hu : E.universal)
    (dim : Module.finrank K (lieSpace A.variety A.origin) = 1) :
    letI := emb.toAlgebra
    ∃ f : Kˣ →* Multiplicative (PadicComplex p),
      NormalizedLog p (algebraMap K (PadicComplex p)) f ∧
      (∀ g, NormalizedLog p (algebraMap K (PadicComplex p)) g → g = f) ∧
      ∃ (chart : E.parameters (Fin 2)) (l : E.points →+ (Fin 2 → PadicComplex p)),
        E.goodParameters chart ∧ E.normalizedLog p chart l ∧
        ∃ c : (E.project (fieldSource K)).ker →+ K,
        ∀ R : E.points, (∀ n : ℤ, n • E.project (fieldSource K) R = 0 → n = 0) →
        AlgebraicIndependent K ![l R 0,l R 1] ∧ (∃ Y, c Y ≠ 0) ∧ ∀ Y : (E.project (fieldSource K)).ker, l Y.val = ![0,algebraMap K (PadicComplex p) (c Y)] ∧
        (∀ n : ℕ, l (n • R + Y.val) 0 = n • l R 0 ∧
          l (n • R + Y.val) 1 = n • l R 1 + algebraMap K (PadicComplex p) (c Y)) ∧
        RingHom.ker (aeval ![l R 0,l R 1,l (2 • R + Y.val) 0,l (2 • R + Y.val) 1] :
          MvPolynomial (Fin 4) K →ₐ[K] PadicComplex p) =
          Ideal.span {MvPolynomial.X 2 - 2 * MvPolynomial.X 0, MvPolynomial.X 3 - 2 * MvPolynomial.X 1 - C (c Y)} ∧
        ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ℓ ≠ p →
        let a := Units.mk0 (ℓ : K) (by exact_mod_cast hℓ.ne_zero)
        AlgebraicIndependent K ![l R 0,l R 1,(f a).toAdd] ∧
        RingHom.ker (aeval ![l R 0,l R 1,l (2 • R + Y.val) 0,l (2 • R + Y.val) 1,(f a).toAdd] :
          MvPolynomial (Fin 5) K →ₐ[K] PadicComplex p) =
          Ideal.span {MvPolynomial.X 2 - 2 * MvPolynomial.X 0, MvPolynomial.X 3 - 2 * MvPolynomial.X 1 - C (c Y)} := by
  letI := emb.toAlgebra
  obtain ⟨f,hf,uniq,chart,l,hc,hl,c,H⟩ := exampleEllipticReverseActual periods finiteFlat model normalization cd lgk extension comparison boundary flat height dimension torsion cor ball fw p emb hu dim
  refine ⟨f,hf,uniq,chart,l,hc,hl,c,?_⟩
  intro R hr
  refine ⟨?_,H R hr⟩
  obtain ⟨ℓ,hlt,hℓ⟩ := Nat.exists_infinite_primes (p+1)
  have hi := (((H R hr).2 0).2.2.2 ℓ hℓ (by omega)).1
  let i : Fin 2 → Fin 3 := ![0,1]
  have inj : Function.Injective i := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [i]
  have h := hi.comp i inj
  convert h using 1
  funext a
  fin_cases a <;> rfl
end Q484.ReceivingFull
