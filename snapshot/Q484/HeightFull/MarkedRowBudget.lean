import Q484.HeightFull.MarkedActualCurve
import Q484.HeightFull.AbscissaRows
import Q484.HeightFull.AbscissaAll

namespace Q484.HeightFull
open NumberField Q484.Local Q484.Height Q484.Height.MarkedProjection Q484.AddChange Real
open scoped Classical
set_option maxHeartbeats 2200000
variable {I F : Type} {K : I → Type} [Field F] [NumberField F]
    [Fintype I] [∀ i, Fintype (K i)]

theorem markedRowBudget {ok : Prop} (a : Values (F:=F) K)
    (xp xm : ∀ i, K i → F) (N : ℕ) (hN : 0 < N)
    (T A B : ℝ) (hT : 0 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : ok → ∃ j : ℕ, j ≤ N ∧ (j:F) / N = a.X)
    (habs : ok → jointEnvelope (markedAbscissas a xp xm) T)
    (hcurve : ok → jointEnvelope (markedAbscissas a xp xm) T →
      jointEnvelope (markedCurveOutputs a) (4*(A+T)))
    (hvec : ok → jointEnvelope (fun z => ∃ i, a.W i = z) T →
      jointEnvelope (fun z => ∃ i, a.B i = z) (B*(1+log N)))
    (c : FinitePlace F → ℝ) (b : InfinitePlace F → ℝ)
    (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hc : ∀ v, 0 ≤ c v) (hb : ∀ v, 0 ≤ b v)
    (fixed : ∀ s, coefficientCost s c b ≤ C)
    (fin : ok → ∀ (v : FinitePlace F) i j, ∃ l : ℝ, l ≤ lambdaFinite (markedXs a xp xm) v ∧
      log (max 1 (max (v (a.Y i j)) (v ((a.Y i j)⁻¹)))) ≤ c v + M * l)
    (arch : ok → ∀ (v : InfinitePlace F) i j, ∃ l : ℝ, l ≤ lambdaInfinite (markedXs a xp xm) v ∧
      log (max 1 (max ‖v.embedding (a.Y i j)‖ ‖v.embedding ((a.Y i j)⁻¹)‖)) ≤ b v + M * l) :
    let D := C + M * ((Fintype.card (I ⊕ (Σ i, K i) ⊕ (Σ i, K i)) : ℝ) / 2 * T)
    jointEnvelope (fun z => ∃ j, ratio (point ok a) j = z)
      (7 * ((1 + B + 4*(A+T) + D) * (1+log N))) := by
  intro D
  have hd : 0 ≤ D := by unfold D; positivity
  have hl : 0 ≤ log N := Real.log_nonneg (by exact_mod_cast hN)
  let H := (1 + B + 4*(A+T) + D) * (1+log N)
  have hbig : 1 + B + 4*(A+T) + D ≤ H :=
    le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hl)
  have hxH : log N ≤ H := by
    have hm : 1*(1+log N) ≤ H := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hvH : B*(1+log N) ≤ H :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hwH : 4*(A+T) ≤ H := by linarith
  have hyH : D ≤ H := by linarith
  have curve (h : ok) := hcurve h (habs h)
  have units (h : ok) := markedUnitRowsAbscissas a xp xm c b C M T hM hc hb fixed
    (habs h) (fin h) (arch h)
  refine markedRatioRows a H (hl.trans hxH) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro h
    exact (ratioEnvelope (L:=F) N hN).mono (by rintro _ rfl; exact hx h) hxH
  · intro h
    exact (hvec h ((habs h).mono (fun _ hz => .inl hz) le_rfl)).mono (fun _ hz => hz) hvH
  · exact fun h => (curve h).mono (fun _ hz => .inl hz) hwH
  · exact fun h => (curve h).mono (fun _ hz => .inr (.inl hz)) hwH
  · exact fun h => (curve h).mono (fun _ hz => .inr (.inr hz)) hwH
  · exact fun h => (units h).1.mono (fun _ hz => hz) hyH
  · exact fun h => (units h).2.mono (fun _ hz => hz) hyH

#print axioms markedRowBudget
end Q484.HeightFull
