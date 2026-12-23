import Q484.QuantFull.MeasureRestriction
import Q484.QuantFull.AllMeasureBases
namespace Q484.Quant
open Q484.QuantTheta

def emptyBlock132 (T : Type) : (Fin 0 ⊕ T) ≃ T where
  toFun := Sum.elim Fin.elim0 id
  invFun := Sum.inr
  left_inv := by
    rintro (i|t)
    · exact Fin.elim0 i
    · rfl
  right_inv _ := rfl

theorem recovery132Cond {K M T : Type} [Field K] [NormedField M] [Algebra K M]
    [CharZero M] [IsUltrametricDist M] [IsAlgClosed M] [Fintype T] [Nonempty T]
    (p : Fin 0 → M) (z : T → M)
    (hm : measuredCoordinates (K:=K) (2*0 + Fintype.card T) (Sum.elim p z))
    {d r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r) {E : ℝ}
    (he : criticalExponent (Fintype.card T) (d*r) < E) :
    IntegralMeasure z (d*r) E ∧ UniformFieldMeasure z r d E := by
  classical
  have hpos : 0 < E := lt_of_le_of_lt (by unfold criticalExponent; positivity) he
  have hdeg : 2 ≤ d*r := hr.trans (by simpa using Nat.mul_le_mul_right r hd)
  have h := (exactHeightMeasure_iff_integral hpos.le).mp
    ((hm.2 ⟨Sum.inr (Classical.arbitrary T)⟩).1 (d*r) hdeg E (by simpa using he))
  let e := (emptyBlock132 T).symm.toEmbedding
  have eq : Sum.elim p z ∘ e = z := by funext i; rfl
  have hi := h.restrict e
  have hu := h.restrictUniform (d:=d) (r:=r) e hpos
  rw [eq] at hi hu
  exact ⟨hi,hu⟩
end Q484.Quant
