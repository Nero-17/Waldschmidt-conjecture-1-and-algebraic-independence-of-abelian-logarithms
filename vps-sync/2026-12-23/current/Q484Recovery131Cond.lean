import JActualNinth16
import JActualSixth14
import JActualEighth16
import Q484.QuantFull.AllPlacesBoundedDegree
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
open Q484.Quant
theorem recovery131Cond (refs : MixedArithmeticReferences) (cd : productKummerLower) (lgk : LGKTheoremOne)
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
    ∀ b : Basis (Fin (2*g)) K (lieSpace E.total E.origin),
      ∃ log : E.points →+ (Fin (2*g) → L),
        (∀ C : E.parameters (Fin (2*g)), E.goodParameters C →
          (∀ v i, Lie.eval E.total E.origin v (C.germ i) = b.repr v i) →
          E.normalizedLog p C log) ∧
        ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
        ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
        ∀ a : T → Kˣ, independentModP u a →
        ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
        0 < 2*g + Fintype.card T →
        ∀ d r : ℕ, 1 ≤ d → 2 ≤ r → ∀ D : ℝ, criticalExponent (2*g + Fintype.card T) (d*r) < D →
        let z := Sum.elim (log x) (fun i => (f (a i)).toAdd)
        ∃ y : T → Kˣ, (∀ i, ‖algebraMap K L (y i : K)‖ = 1) ∧
          independentModP u y ∧ (∀ i, f (y i) = f (a i)) ∧
          ExactHeightMeasure z (d*r) D ∧ UniformFieldMeasure z r d D := by
  intro g b
  letI : IsUltrametricDist L := (local_norm p L).1
  obtain ⟨log,hn,h⟩ := (all_places_measure_bases refs cd lgk flux seed height dimension torsion
    cor ball fw K p L hd A E hu).1 b
  obtain ⟨logField,hField,hnum⟩ := ninth16FullMixed refs cd lgk flux seed height
    dimension torsion cor ball fw K p L hd A E hu b
  obtain ⟨C,hC,ec⟩ := E.basisChart b
  have same : logField = log :=
    E.normalizedLog_unique p C logField log (hField C hC ec) (hn C hC ec)
  subst logField
  refine ⟨log,hn,?_⟩
  intro x hx T _ u hp a ha f hf hpos d r hdeg hr D hD z
  letI : Nonempty (Fin (2*g) ⊕ T) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact hpos)
  obtain ⟨y,hy,heq,hind⟩ := Q484.Rank.sixth14UnitCoordinates p u hp f hf a ha
  refine ⟨y,hy,hind,heq,?_⟩
  have hz : z = Sum.elim (log x) (fun i => (f (y i)).toAdd) := by
    funext i
    cases i with
    | inl j => rfl
    | inr j => exact congrArg Multiplicative.toAdd (heq j).symm
  rw [hz]
  have integerMeasure := (((h x hx).2 T u hp y hind f hf).2 inferInstance).1
  have hdr : 2 ≤ d*r := hr.trans (by simpa only [one_mul] using Nat.mul_le_mul_right r hdeg)
  exact ⟨integerMeasure (d*r) hdr D hD,
    hnum x hx T u hp y hind f hf hpos d r hdeg hr D hD⟩

#print axioms recovery131Cond
end Q484.ReceivingFull
