import Q484.Spectral.SJActualInjective23
import Q484.QuantFull.AllPlacesBoundedDegree
import Q484.Main.SectionOne
open Module

open Q484.QuantTheta Q484.Quant Q484.Mixed Q484.Main Q484.Geometry
open Q484.Spectral Q484.Perimeter Q484.OneEquation Q484.General MvPolynomial
open Q484.Crystal.NeroFirstCopy Q484.Tensor
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

theorem basis_exact_height_actual_length (refs : ClassicalReferences)
    (cd : productKummerLower) (lgk : LGKTheoremOne)
    (source : n7PositiveExtension)
    (boundary : sjATG71N7 n6CompleteTargets)
    (plane : ∃ raw : ProbeGlobalCost, SJPlaneN7 raw)
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z}) (A : AbelianVariety K)
    (E : VectorExtension A) (hu : E.universal) :
    let g := finrank K (lieSpace A.variety A.origin)
    ∀ b : Basis (Fin g) K (lieSpace A.variety A.origin),
      ∀ x : A.points, A.cyclicDense x →
        (∀ r : ℕ, 2 ≤ r → ∀ D : ℝ,
          criticalExponent (2*g) r < D → 0 < g →
          ExactHeightMeasure (A.basisLog b p L x) r D) ∧
        ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
        ∀ a : T → Kˣ, independentModP u a →
        ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
        ∀ r : ℕ, 2 ≤ r → ∀ D : ℝ,
          criticalExponent (2*g + Fintype.card T) r < D →
          Nonempty (Fin g ⊕ T) →
          ExactHeightMeasure (Sum.elim (A.basisLog b p L x)
            (fun i => (f (a i)).toAdd)) r D := by
  obtain ⟨flux, seed⟩ := firstSpectrumActualInjective23 source boundary plane
  have measures := all_places_measure_bases (arithmeticReferences refs.inputs) cd lgk flux seed
    refs.symmetric refs.dimension refs.torsion refs.distance refs.ball refs.characterBound
    K p L hd A E hu
  intro g b x hx
  obtain ⟨pureBound, mixedBound⟩ := measures.2 b x hx
  constructor
  · intro r hr D he hg
    exact (pureBound.2 (Fintype.card_pos_iff.mp (by simp only [Fintype.card_fin]; omega))).1 r hr D he
  · intro T _ u hp a ha f hf r hr D he hn
    exact ((mixedBound T u hp a ha f hf).2 hn).1 r hr D he

#print axioms basis_exact_height_actual_length
end Q484.ReceivingFull

