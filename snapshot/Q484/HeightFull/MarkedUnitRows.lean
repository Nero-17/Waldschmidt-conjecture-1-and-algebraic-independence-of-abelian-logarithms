import Q484.HeightFull.MarkedRatioPlace
import Q484.HeightFull.MarkedUnitRow

namespace Q484.HeightFull
open NumberField Q484.Local Q484.Height.MarkedProjection Real
open scoped Classical
variable {F I : Type} [Field F] {K : I → Type}

theorem markedUnitPlace (a : Values (F:=F) K) (v : F → ℝ)
    (C M H A : ℝ) (hM : 0 ≤ M) (budget : C + M * H ≤ A)
    (bound : ∀ i j, ∃ l : ℝ, l ≤ H ∧
      log (max 1 (max (v (a.Y i j)) (v ((a.Y i j)⁻¹)))) ≤ C + M * l) :
    (∀ i j, v (a.Y i j) ≤ exp A) ∧ (∀ i j, v ((a.Y i j)⁻¹) ≤ exp A) := by
  have both (i : I) (j : K i) :
      max (v (a.Y i j)) (v ((a.Y i j)⁻¹)) ≤ exp A := by
    obtain ⟨l,hl,h⟩ := bound i j
    exact (le_max_right (1 : ℝ) _).trans ((Real.log_le_iff_le_exp
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mp
        (h.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hl hM) C).trans budget)))
  exact ⟨fun i j => (le_max_left _ _).trans (both i j),
    fun i j => (le_max_right _ _).trans (both i j)⟩

variable [NumberField F]

theorem markedUnitRows (a : Values (F:=F) K)
    (c f : FinitePlace F → ℝ) (b g : InfinitePlace F → ℝ)
    (C M H A : ℝ) (hM : 0 ≤ M) (budget : C + M * H ≤ A)
    (hc : ∀ v, 0 ≤ c v) (hf : ∀ v, 0 ≤ f v)
    (hb : ∀ v, 0 ≤ b v) (hg : ∀ v, 0 ≤ g v)
    (fixed : ∀ s, coefficientCost s c b ≤ C)
    (deleted : ∀ s, coefficientCost s f g ≤ H)
    (fin : ∀ (v : FinitePlace F) i j, ∃ l : ℝ, l ≤ f v ∧
      log (max 1 (max (v (a.Y i j)) (v ((a.Y i j)⁻¹)))) ≤ c v + M * l)
    (arch : ∀ (v : InfinitePlace F) i j, ∃ l : ℝ, l ≤ g v ∧
      log (max 1 (max ‖v.embedding (a.Y i j)‖ ‖v.embedding ((a.Y i j)⁻¹)‖)) ≤ b v + M * l) :
    jointEnvelope (fun z => ∃ i j, a.Y i j = z) A ∧
    jointEnvelope (fun z => ∃ i j, (a.Y i j)⁻¹ = z) A := by
  have cost (s : Finset (FinitePlace F)) :
      coefficientCost s (fun v => c v + M * f v) (fun v => b v + M * g v) ≤ A := by
    have scale : coefficientCost s (fun v => M * f v) (fun v => M * g v) =
        M * coefficientCost s f g := by
      simp only [coefficientCost, mul_add, Finset.mul_sum, mul_div_assoc,
        mul_left_comm M]
    rw [coefficientCost_add, scale]
    exact (add_le_add (fixed s) (mul_le_mul_of_nonneg_left (deleted s) hM)).trans budget
  have fn := fun (v : FinitePlace F) => markedUnitPlace a (fun x => v x) (c v) M (f v) _ hM le_rfl (fin v)
  have ar := fun (v : InfinitePlace F) =>
    markedUnitPlace a (fun x => ‖v.embedding x‖) (b v) M (g v) _ hM le_rfl (arch v)
  constructor <;>
    refine ⟨fun v => c v + M * f v, fun v => b v + M * g v,
      fun v => add_nonneg (hc v) (mul_nonneg hM (hf v)),
      fun v => add_nonneg (hb v) (mul_nonneg hM (hg v)), ?_, ?_, cost⟩
  · rintro v _ ⟨i,j,rfl⟩
    exact (fn v).1 i j
  · rintro v _ ⟨i,j,rfl⟩
    exact (ar v).1 i j
  · rintro v _ ⟨i,j,rfl⟩
    exact (fn v).2 i j
  · rintro v _ ⟨i,j,rfl⟩
    exact (ar v).2 i j

#print axioms markedUnitRows
end Q484.HeightFull
