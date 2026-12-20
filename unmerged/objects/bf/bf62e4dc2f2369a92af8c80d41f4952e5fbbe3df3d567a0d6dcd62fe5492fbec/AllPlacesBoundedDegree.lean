import Q484.ReceivingFull.AllPlacesMixedLogarithm
import Q484.QuantFull.BoundedDegree
import Q484.QuantFull.QuotientMeasureBasis
import Q484.QuantFull.AllMeasureBases
open Module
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
theorem all_places_bounded_degree (refs : MixedArithmeticReferences) (cd : productKummerLower) (lgk : LGKTheoremOne)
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
      (i : Fin r) (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i)), Q484.ChartFull.characterSection84 E emb i q) :
    boundedDegreeMixedLogarithm := by
  have main := all_places_mixed_logarithm refs cd lgk flux seed height dimension torsion cor ball fw
  exact bounded_degree_mixed_logarithm refs cd main flux seed height dimension torsion cor ball fw

#print axioms all_places_bounded_degree

theorem all_places_measure_bases (refs : MixedArithmeticReferences) (cd : productKummerLower) (lgk : LGKTheoremOne)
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

    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z}) (A : AbelianVariety K)
    (E : VectorExtension A) (hu : E.universal) :
    let g := finrank K (lieSpace A.variety A.origin)
    (∀ b : Basis (Fin (2*g)) K (lieSpace E.total E.origin),
      ∃ log : E.points →+ (Fin (2*g) → L),
        (∀ C : E.parameters (Fin (2*g)), E.goodParameters C →
          (∀ v i, Lie.eval E.total E.origin v (C.germ i) = b.repr v i) →
          E.normalizedLog p C log) ∧
        ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
          measuredCoordinates (K:=K) (2*g) (log x) ∧
          ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
            ∀ a : T → Kˣ, independentModP u a →
            ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
              measuredCoordinates (K:=K) (2*g + Fintype.card T)
                (Sum.elim (log x) (fun i => (f (a i)).toAdd))) ∧
    ∀ b : Basis (Fin g) K (lieSpace A.variety A.origin),
      ∀ x : A.points, A.cyclicDense x →
        measuredCoordinates (K:=K) (2*g) (A.basisLog b p L x) ∧
        ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
          ∀ a : T → Kˣ, independentModP u a →
          ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
            measuredCoordinates (K:=K) (2*g + Fintype.card T)
              (Sum.elim (A.basisLog b p L x) (fun i => (f (a i)).toAdd)) := by
  exact allMeasureBases (all_places_bounded_degree refs cd lgk flux seed height dimension torsion
    cor ball fw) K p L hd A E hu (dimension A)

#print axioms all_places_measure_bases
end Q484.ReceivingFull
