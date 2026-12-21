import Q484.QuantFull.MeasureRestriction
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
theorem native16PureTorus (refs : MixedArithmeticReferences) (cd : productKummerLower) (lgk : LGKTheoremOne)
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
    ∀ b : Basis (Fin g) K (lieSpace A.variety A.origin),
    ∀ x : A.points, A.cyclicDense x →
    ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
    ∀ a : T → Kˣ, independentModP u a →
    ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
    g = 0 → 0 < Fintype.card T →
    ∀ d r : ℕ, 1 ≤ d → 2 ≤ r → ∀ D : ℝ, criticalExponent (Fintype.card T) (d*r) < D →
    let z := fun i => (f (a i)).toAdd
    ExactHeightMeasure z (d*r) D ∧ UniformFieldMeasure z r d D := by
  intro g b x hx T _ u hp a ha f hf hg hT d r hdeg hr D hD z
  letI : IsUltrametricDist L := (local_norm p L).1
  letI : Nonempty T := Fintype.card_pos_iff.mp hT
  letI : Nonempty (Fin g ⊕ T) := ⟨Sum.inr (Classical.arbitrary T)⟩
  have measured := ((all_places_measure_bases refs cd lgk flux seed height dimension torsion
    cor ball fw K p L hd A E hu).2 b x hx).2 T u hp a ha f hf
  have hdr : 2 ≤ d*r := hr.trans (by simpa only [one_mul] using Nat.mul_le_mul_right r hdeg)
  have hpos : 0 < D := lt_of_le_of_lt (by unfold criticalExponent; positivity) hD
  have hthreshold : criticalExponent (2*g + Fintype.card T) (d*r) < D := by
    rw [hg, mul_zero, zero_add]
    exact hD
  have hfull := (measured.2 inferInstance).1 (d*r) hdr D hthreshold
  have hint := (exactHeightMeasure_iff_integral hpos.le).mp hfull
  let e : T ↪ Fin g ⊕ T := ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩
  have htorus : IntegralMeasure z (d*r) D := hint.restrict e
  exact ⟨(exactHeightMeasure_iff_integral hpos.le).mpr htorus,
    uniformFieldMeasure (IntegralMeasure.toField htorus hpos)⟩

#print axioms native16PureTorus
end Q484.ReceivingFull
