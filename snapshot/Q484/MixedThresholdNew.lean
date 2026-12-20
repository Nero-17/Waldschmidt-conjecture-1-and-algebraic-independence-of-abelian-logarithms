import Q484.Spectral.SJActualInjective23
import Q484.QuantFull.AllPlacesBoundedDegree
import Q484.Main.SectionOne
import Q484.MixedNormNew

open Q484.QuantTheta Q484.Quant Q484.Mixed Q484.Main Q484.Geometry
open Q484.Spectral Q484.Perimeter Q484.OneEquation Q484.General MvPolynomial
open Q484.Crystal.NeroFirstCopy Q484.Tensor
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

/-- Use the same normalized logarithm for independence and every degree budget.
The constant precedes the choice of both degrees, field, and embedding. -/
theorem mixed_logarithm_degree_budget (refs : ClassicalReferences)
    (cd : productKummerLower) (lgk : LGKTheoremOne)
    (source : n7PositiveExtension)
    (boundary : sjATG71N7 n6CompleteTargets)
    (plane : ∃ raw : ProbeGlobalCost, SJPlaneN7 raw)
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety K) (U : VectorExtension A) (hu : U.universal)
    (n : ℕ) (C : U.parameters (Fin n)) (hc : U.goodParameters C) :
    ∃ log : U.points →+ (Fin n → L), U.normalizedLog p C log ∧
      ∀ x : U.points, A.cyclicDense (U.project (fieldSource K) x) →
      ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
      ∀ a : T → Kˣ, independentModP u a →
      ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
        let z := Sum.elim (log x) (fun i => (f (a i)).toAdd)
        AlgebraicIndependent K z ∧ (0 < n + Fintype.card T →
          ∀ N : ℕ, 2 ≤ N → ∀ E : ℝ, criticalExponent (n + Fintype.card T) N < E →
          ∃ B : ℝ, 0 < B ∧ ∀ d r : ℕ, 0 < d → 0 < r → d * r ≤ N →
          ∀ {F : Type} [Field F] [NumberField F] (σ : F →+* L), Module.finrank ℚ F ≤ d →
          ∀ (g : MvPolynomial (Fin n ⊕ T) F) (H : ℝ), g ≠ 0 → g.totalDegree ≤ r → 2 ≤ H →
          (∀ m ∈ g.support, WeilHeightLE (g.coeff m) H d) →
          0 < ‖eval z (MvPolynomial.map σ g)‖ ∧
          -Real.log ‖eval z (MvPolynomial.map σ g)‖ ≤ (2 : ℝ) ^ (B * Real.log H ^ E)) := by
  obtain ⟨flux, seed⟩ := firstSpectrumActualInjective23 source boundary plane
  have main := all_places_bounded_degree (arithmeticReferences refs.inputs) cd lgk flux seed
    refs.symmetric refs.dimension refs.torsion refs.distance refs.ball refs.characterBound
  obtain ⟨log, hlog, h⟩ := (main K p L dense A U hu).2 n C hc
  refine ⟨log, hlog, ?_⟩
  intro x hx T _ u hu' a ha f hf z
  obtain ⟨hi, hm⟩ := h x hx T u hu' a ha f hf
  refine ⟨hi, ?_⟩
  intro hn N hN E he
  letI : Nonempty (Fin n ⊕ T) := Fintype.card_pos_iff.mp (by simpa using hn)
  letI : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have hE : 0 < E := lt_of_le_of_lt (by unfold criticalExponent; positivity) he
  exact uniformNormDegreeBudget ((exactHeightMeasure_iff_integral hE.le).mp
    ((hm hn).1 N hN E he)) hE

#print axioms mixed_logarithm_degree_budget
end Q484.ReceivingFull

