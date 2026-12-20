import Q484.HeightFull.MarkedUnitRows
+import Q484.AddChange.Restriction

namespace Q484.HeightFull
open NumberField Q484.Local Q484.Height.MarkedProjection Q484.Height.MarkedUnit
open Filter MvPolynomial Real
open scoped Classical

variable {F I : Type} [Field F] {K : I → Type}

theorem markedUnitAssembly [NumberField F] [Fintype I] [∀ i, Fintype (K i)]
    (a : Values (F:=F) K) (h : (Σ i, K i) → ℝ) (A : ℝ) (budget : ∑ t, h t ≤ A)
    (rows : ∀ i j, jointEnvelope (fun z => a.Y i j = z ∨ (a.Y i j)⁻¹ = z) (h ⟨i,j⟩)) :
    jointEnvelope (fun z => ∃ i j, a.Y i j = z) A ∧
    jointEnvelope (fun z => ∃ i j, (a.Y i j)⁻¹ = z) A := by
  have e := projectiveFamilySum
    (family := fun t : Σ i, K i => fun z => a.Y t.1 t.2 = z ∨ (a.Y t.1 t.2)⁻¹ = z)
    (H:=h) (fun t => rows t.1 t.2) Finset.univ
  constructor
  · refine e.mono ?_ budget
    rintro z ⟨i,j,hz⟩
    exact ⟨⟨i,j⟩, Finset.mem_univ _, .inl hz⟩
  · refine e.mono ?_ budget
    rintro z ⟨i,j,hz⟩
    exact ⟨⟨i,j⟩, Finset.mem_univ _, .inr hz⟩

theorem unitPair {x y c : ℝ} (h : log (max 1 (max x y)) ≤ c) :
    x ≤ exp c ∧ y ≤ exp c := by
  have t := (le_max_right (1:ℝ) (max x y)).trans ((Real.log_le_iff_le_exp
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mp h)
  exact ⟨(le_max_left _ _).trans t,(le_max_right _ _).trans t⟩

theorem unitEnvelope [NumberField F] (y : F)
    (c f : FinitePlace F → ℝ) (b g : InfinitePlace F → ℝ)
    (C M H : ℝ) (hM : 0 ≤ M)
    (hc : ∀ v, 0 ≤ c v) (hf : ∀ v, 0 ≤ f v)
    (hb : ∀ v, 0 ≤ b v) (hg : ∀ v, 0 ≤ g v)
    (fixed : ∀ s, coefficientCost s c b ≤ C)
    (deleted : ∀ s, coefficientCost s f g ≤ H)
    (fin : ∀ v : FinitePlace F, log (max 1 (max (v y) (v y⁻¹))) ≤ c v + M * f v)
    (arch : ∀ v : InfinitePlace F, log (max 1 (max ‖v.embedding y‖ ‖v.embedding y⁻¹‖)) ≤
      b v + M * g v) :
    jointEnvelope (fun z => y = z ∨ y⁻¹ = z) (C + M * H) := by
  refine ⟨fun v => c v + M * f v, fun v => b v + M * g v,
    fun v => add_nonneg (hc v) (mul_nonneg hM (hf v)),
    fun v => add_nonneg (hb v) (mul_nonneg hM (hg v)), ?_, ?_, ?_⟩
  · rintro v _ (rfl|rfl)
    · exact (unitPair (fin v)).1
    · exact (unitPair (fin v)).2
  · rintro v _ (rfl|rfl)
    · exact (unitPair (arch v)).1
    · exact (unitPair (arch v)).2
  · intro s
    have scale : coefficientCost s (fun v => M * f v) (fun v => M * g v) =
        M * coefficientCost s f g := by
      simp only [coefficientCost, mul_add, Finset.mul_sum, mul_div_assoc, mul_left_comm M]
    rw [coefficientCost_add, scale]
    exact add_le_add (fixed s) (mul_le_mul_of_nonneg_left (deleted s) hM)

#print axioms markedUnitAssembly
#print axioms unitEnvelope
end Q484.HeightFull
