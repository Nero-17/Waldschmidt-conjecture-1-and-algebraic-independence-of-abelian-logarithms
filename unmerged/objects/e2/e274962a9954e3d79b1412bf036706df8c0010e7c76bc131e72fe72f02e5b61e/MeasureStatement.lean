import Q484.Mixed.Statement
import Q484.QuantFull.Endpoint
import Q484.QuantFull.UniformFieldMeasure

namespace Q484.QuantTheta
open Q484.Geometry Q484.Mixed Q484.Quant
open scoped CategoryTheory.MonObj

def boundedDegreeMixedLogarithm : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (A : AbelianVariety K) (E : VectorExtension A), E.universal →
      Function.Surjective (E.project (fieldSource K)) ∧
      ∀ (n : ℕ) (C : E.parameters (Fin n)), E.goodParameters C →
        ∃ log : E.points →+ (Fin n → L), E.normalizedLog p C log ∧
          ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
            ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
            ∀ a : T → Kˣ, independentModP u a →
            ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
              let z := Sum.elim (log x) (fun i => (f (a i)).toAdd)
              AlgebraicIndependent K z ∧ (0 < n + Fintype.card T →
                (∀ r : ℕ, 2 ≤ r → ∀ E : ℝ, criticalExponent (n + Fintype.card T) r < E →
                  ExactHeightMeasure z r E) ∧
                (∀ d₀ : ℕ, 1 ≤ d₀ → ∀ r : ℕ, 2 ≤ r → ∀ E : ℝ,
                  criticalExponent (n + Fintype.card T) (d₀*r) < E → UniformFieldMeasure z r d₀ E))

def PositiveBoundedDegreeMixedLogarithm : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (A : AbelianVariety K) (E : VectorExtension A), E.universal →
      Function.Surjective (E.project (fieldSource K)) ∧
      ∀ (n : ℕ) (C : E.parameters (Fin n)), E.goodParameters C →
        ∃ log : E.points →+ (Fin n → L), E.normalizedLog p C log ∧
          ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
            ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
            ∀ a : T → Kˣ, independentModP u a →
            ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
              let z := Sum.elim (log x) (fun i => (f (a i)).toAdd)
              AlgebraicIndependent K z ∧ (0 < n →
                (∀ r : ℕ, 2 ≤ r → ∀ E : ℝ, criticalExponent (n + Fintype.card T) r < E →
                  ExactHeightMeasure z r E) ∧
                (∀ d₀ : ℕ, 1 ≤ d₀ → ∀ r : ℕ, 2 ≤ r → ∀ E : ℝ,
                  criticalExponent (n + Fintype.card T) (d₀*r) < E → UniformFieldMeasure z r d₀ E))

theorem measureStatement {n : ℕ} {T M : Type} [Fintype T] [NormedField M] [CharZero M]
    [IsUltrametricDist M] [IsAlgClosed M] (z : Fin n ⊕ T → M)
    (hpos : 0 < n + Fintype.card T)
    (h : ∀ r : ℕ, 2 ≤ r → ∀ E : ℝ, criticalExponent (n + Fintype.card T) r < E →
      IntegralMeasure z r E) :
      (∀ r : ℕ, 2 ≤ r → ∀ E : ℝ, criticalExponent (n + Fintype.card T) r < E →
        ExactHeightMeasure z r E) ∧
      (∀ d₀ : ℕ, 1 ≤ d₀ → ∀ r : ℕ, 2 ≤ r → ∀ E : ℝ,
        criticalExponent (n + Fintype.card T) (d₀*r) < E → UniformFieldMeasure z r d₀ E) := by
  have hcard : Fintype.card (Fin n ⊕ T) = n + Fintype.card T := by simp
  letI : Nonempty (Fin n ⊕ T) := Fintype.card_pos_iff.mp (hcard.symm ▸ hpos)
  constructor
  · intro r hr E he
    have hE : 0 ≤ E := le_trans (by unfold criticalExponent; positivity) he.le
    exact (exactHeightMeasure_iff_integral hE).mpr (h r hr E he)
  · intro d₀ hd r hr E he
    have hdr : 2 ≤ d₀*r := hr.trans (Nat.le_mul_of_pos_left r hd)
    have hE : 0 < E := lt_of_le_of_lt (by unfold criticalExponent; positivity) he
    classical
    exact uniformFieldMeasure ((h (d₀*r) hdr E he).toField hE)

#print axioms measureStatement
end Q484.QuantTheta
