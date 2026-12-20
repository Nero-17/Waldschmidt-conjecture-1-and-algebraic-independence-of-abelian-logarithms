import Q484.HeightFull.AbscissaValues
import Q484.HeightFull.AbscissaLambda
import Q484.HeightFull.MarkedUnitRows

namespace Q484.HeightFull
open NumberField Q484.Local Q484.Height Q484.Height.MarkedProjection Real
variable {I F : Type} {K : I → Type} [Field F] [NumberField F]
    [Fintype I] [∀ i, Fintype (K i)]

theorem markedUnitRowsAbscissas
    (a : Values (F:=F) K) (xp xm : ∀ i, K i → F)
    (c : FinitePlace F → ℝ) (b : InfinitePlace F → ℝ)
    (C M T : ℝ) (hM : 0 ≤ M)
    (hc : ∀ v, 0 ≤ c v) (hb : ∀ v, 0 ≤ b v)
    (fixed : ∀ s, coefficientCost s c b ≤ C)
    (hx : jointEnvelope (markedAbscissas a xp xm) T)
    (fin : ∀ (v : FinitePlace F) i j, ∃ l : ℝ, l ≤ lambdaFinite (markedXs a xp xm) v ∧
      log (max 1 (max (v (a.Y i j)) (v ((a.Y i j)⁻¹)))) ≤ c v + M * l)
    (arch : ∀ (v : InfinitePlace F) i j, ∃ l : ℝ, l ≤ lambdaInfinite (markedXs a xp xm) v ∧
      log (max 1 (max ‖v.embedding (a.Y i j)‖ ‖v.embedding ((a.Y i j)⁻¹)‖)) ≤ b v + M * l) :
    let A := C + M * ((Fintype.card (I ⊕ (Σ i, K i) ⊕ (Σ i, K i)) : ℝ) / 2 * T)
    jointEnvelope (fun z => ∃ i j, a.Y i j = z) A ∧
    jointEnvelope (fun z => ∃ i j, (a.Y i j)⁻¹ = z) A := by
  obtain ⟨hf,hg,hcost⟩ := abscissaLambda _ (markedXsEnvelope a xp xm hx)
  exact markedUnitRows a c _ b _ C M _ _ hM le_rfl hc hf hb hg fixed hcost fin arch

#print axioms markedUnitRowsAbscissas
end Q484.HeightFull
