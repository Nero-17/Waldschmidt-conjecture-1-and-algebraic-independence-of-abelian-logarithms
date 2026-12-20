import Q484.ReceivingFull.AllPlacesMixedLogarithm
import Q484.Unnumbered.EllipticPrimeCpN7
import Q484.Unnumbered.EllipticKernelValueN7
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

set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
open Q484.Unnumbered Q484.Rank Matrix
theorem elliptic_actual_full_n7 (refs : MixedArithmeticReferences) (cd : productKummerLower) (lgk : LGKTheoremOne)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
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
        ∀ Y : (E.project (fieldSource K)).ker, l Y.val = ![0,algebraMap K (PadicComplex p) (c Y)] ∧
        ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ℓ ≠ p →
        let a := Units.mk0 (ℓ : K) (by exact_mod_cast hℓ.ne_zero)
        RingHom.ker (aeval ![l R 0,l R 1,l (2 • R + Y.val) 0,l (2 • R + Y.val) 1,(f a).toAdd] :
          MvPolynomial (Fin 5) K →ₐ[K] PadicComplex p) =
          Ideal.span {X 2 - 2 * X 0, X 3 - 2 * X 1 - C (c Y)} := by
  letI := emb.toAlgebra
  have main := all_places_mixed_logarithm refs cd lgk flux seed height dimension torsion cor ball fw
  obtain ⟨f,hf,uniq,chart,l,hc,hl,all⟩ := elliptic_prime_cp_example main p emb hu (dimension A) dim
  obtain ⟨c,read,_⟩ := elliptic_kernel_value hc hl
  refine ⟨f,hf,uniq,chart,l,hc,hl,c,?_⟩
  intro R hr Y
  obtain ⟨b,hb,eq⟩ := all R hr Y.val Y.property
  have agree : b = c Y := (algebraMap K (PadicComplex p)).injective
    ((congrFun hb 1).symm.trans (read Y))
  subst b
  exact ⟨hb,eq⟩

#print axioms elliptic_actual_full_n7
end Q484.ReceivingFull
