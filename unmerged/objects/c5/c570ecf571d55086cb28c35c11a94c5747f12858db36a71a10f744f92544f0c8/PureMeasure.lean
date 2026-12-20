import Q484.QuantFull.MeasureStatement
import Q484.QuantFull.MeasureRestriction
import Q484.Geometry.LocalNorm

namespace Q484.QuantTheta
open Q484.Mixed Q484.Geometry Q484.Quant

theorem pureMeasure (K : Type) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [hp : Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    {n : ℕ} (N : ℕ) (z : Fin n → L)
    (h : ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
      ∀ a : T → Kˣ, independentModP u a →
      ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
        let y := Sum.elim z (fun i => (f (a i)).toAdd)
        AlgebraicIndependent K y ∧ (0 < n + Fintype.card T →
          (∀ r : ℕ, 2 ≤ r → ∀ E : ℝ, criticalExponent (N + Fintype.card T) r < E →
            ExactHeightMeasure y r E) ∧
          (∀ d₀ : ℕ, 1 ≤ d₀ → ∀ r : ℕ, 2 ≤ r → ∀ E : ℝ,
            criticalExponent (N + Fintype.card T) (d₀*r) < E → UniformFieldMeasure y r d₀ E))) :
    AlgebraicIndependent K z ∧ (0 < n →
      (∀ r : ℕ, 2 ≤ r → ∀ E : ℝ, criticalExponent N r < E → ExactHeightMeasure z r E) ∧
      (∀ d₀ : ℕ, 1 ≤ d₀ → ∀ r : ℕ, 2 ≤ r → ∀ E : ℝ,
        criticalExponent N (d₀*r) < E → UniformFieldMeasure z r d₀ E)) := by
  letI : IsUltrametricDist L := (local_norm p L).1
  obtain ⟨f,hf,_⟩ := normalized_log_exists_unique (local_norm p L).2.2.1 (algebraMap K L)
  let u : Kˣ := Units.mk0 (p : K) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  let a : Empty → Kˣ := Empty.elim
  have ha : independentModP u a := fun _ _ _ _ _ => Subsingleton.elim _ _
  obtain ⟨ind,meas⟩ := h Empty u rfl a ha f hf
  let e : Fin n ↪ Fin n ⊕ Empty := ⟨Sum.inl, Sum.inl_injective⟩
  refine ⟨ind.comp e e.injective,?_⟩
  intro hn
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have bounds := (meas (by simpa using hn)).1
  simp only [Fintype.card_empty, Nat.add_zero] at bounds
  have integral (r : ℕ) (hr : 2 ≤ r) (E : ℝ) (he : criticalExponent N r < E) :
      IntegralMeasure z r E := by
    have hE : 0 < E := lt_of_le_of_lt (by unfold criticalExponent; positivity) he
    exact ((exactHeightMeasure_iff_integral hE.le).mp (bounds r hr E he)).restrict e
  constructor
  · intro r hr E he
    have hE : 0 < E := lt_of_le_of_lt (by unfold criticalExponent; positivity) he
    exact (exactHeightMeasure_iff_integral hE.le).mpr (integral r hr E he)
  · intro d hd r hr E he
    have hE : 0 < E := lt_of_le_of_lt (by unfold criticalExponent; positivity) he
    exact uniformFieldMeasure ((integral (d*r) (hr.trans (Nat.le_mul_of_pos_left r hd)) E he).toField hE)

#print axioms pureMeasure
end Q484.QuantTheta

