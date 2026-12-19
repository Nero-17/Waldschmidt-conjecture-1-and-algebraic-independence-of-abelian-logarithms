import Q484.HeightFull.MarkedCurvePrice

namespace Q484.HeightFull
open Q484.Local Q484.Height.MarkedProjection NumberField
set_option maxHeartbeats 2100000
variable {F I : Type} [Field F] {K : I → Type}

structure MarkedCurveEquations (a : Values (F:=F) K) (g₂ g₃ : I → F)
    (t xp xm : ∀ i, K i → F) : Prop where
  eq : ∀ i, a.W' i ^ 2 = 4 * a.W i ^ 3 - g₂ i * a.W i - g₃ i
  ne : ∀ i j, t i j ≠ 0
  plus : ∀ i j, ((a.W' i - t i j)/(2*(a.W i - a.U i j)))^2 = a.W i + a.U i j + xp i j
  minus : ∀ i j, ((a.W' i + t i j)/(2*(a.W i - a.U i j)))^2 = a.W i + a.U i j + xm i j

def markedCurveInputs (a : Values (F:=F) K) (g₂ g₃ : I → F)
    (t xp xm : ∀ i, K i → F) (z : F) : Prop :=
  z = 2 ∨ z = 4 ∨ (∃ i, g₂ i = z ∨ g₃ i = z ∨ a.W i = z) ∨
    ∃ i j, a.U i j = z ∨ (t i j)⁻¹ = z ∨ xp i j = z ∨ xm i j = z

def markedCurveOutputs (a : Values (F:=F) K) (z : F) : Prop :=
  (∃ i, a.W i = z) ∨ (∃ i, a.W' i = z) ∨ (∃ i j, (a.W i - a.U i j)⁻¹ = z)

variable {a : Values (F:=F) K} {g₂ g₃ : I → F} {t xp xm : ∀ i, K i → F}

theorem MarkedCurveEquations.bound (h : MarkedCurveEquations a g₂ g₃ t xp xm)
    (two : (2:F) ≠ 0) (v : AbsoluteValue F ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hs : ∀ x y, v (x+y) ≤ Real.exp r * max (v x) (v y))
    (hb : ∀ z, markedCurveInputs a g₂ g₃ t xp xm z → v z ≤ Real.exp r) :
    ∀ z, markedCurveOutputs a z → v z ≤ Real.exp (4*r) := by
  have hB := Real.one_le_exp_iff.mpr hr
  have hx (i : I) := hb _ (.inr (.inr (.inl ⟨i,.inr (.inr rfl)⟩)))
  have hp : Real.exp (4*r) = Real.exp r ^ 4 := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
  rw [hp]
  rintro z (⟨i,rfl⟩|⟨i,rfl⟩|⟨i,j,rfl⟩)
  · exact (hx i).trans (le_self_pow₀ hB (by decide))
  · exact (markedCurveOrdinate v _ hB hs _ _ _ _ (h.eq i) (hx i) (hb _ (.inr (.inl rfl)))
      (hb _ (.inr (.inr (.inl ⟨i,.inl rfl⟩))))
      (hb _ (.inr (.inr (.inl ⟨i,.inr (.inl rfl)⟩))))).trans
        (pow_le_pow_right₀ hB (by decide))
  · apply markedCurveInverse v _ hB hs _ _ _ _ _ _ (h.ne i j) (h.plus i j) (h.minus i j) (hx i)
    · exact hb _ (.inr (.inr (.inr ⟨i,j,.inl rfl⟩)))
    · exact hb _ (.inr (.inr (.inr ⟨i,j,.inr (.inl rfl)⟩)))
    · exact hb _ (.inr (.inr (.inr ⟨i,j,.inr (.inr (.inl rfl))⟩)))
    · exact hb _ (.inr (.inr (.inr ⟨i,j,.inr (.inr (.inr rfl))⟩)))
    · exact two

variable [NumberField F]

theorem MarkedCurveEquations.finite (h : MarkedCurveEquations a g₂ g₃ t xp xm)
    (v : FinitePlace F) (r : ℝ) (hr : 0 ≤ r)
    (hb : ∀ z, markedCurveInputs a g₂ g₃ t xp xm z → v z ≤ Real.exp r) :
    ∀ z, markedCurveOutputs a z → v z ≤ Real.exp (4*r) := by
  apply h.bound (by norm_num) v.1 r hr _ hb
  intro x y
  exact (map_add_le_max v x y).trans (le_mul_of_one_le_left
    (le_max_of_le_left (NonnegHomClass.apply_nonneg v _)) (Real.one_le_exp_iff.mpr hr))

theorem MarkedCurveEquations.infinite (h : MarkedCurveEquations a g₂ g₃ t xp xm)
    (v : InfinitePlace F) (r : ℝ) (hr : 0 ≤ r)
    (hb : ∀ z, markedCurveInputs a g₂ g₃ t xp xm z → v z ≤ Real.exp r) :
    ∀ z, markedCurveOutputs a z → v z ≤ Real.exp (4*r) := by
  apply h.bound (by norm_num) v.1 r hr _ hb
  intro x y
  have h₂ : (2:ℝ) ≤ Real.exp r := by
    have hv := hb 2 (.inl rfl)
    rw [show (2:F) = ((2:ℕ):F) by norm_num, InfinitePlace.map_natCast] at hv
    norm_num at hv
    exact hv
  refine (v.1.add_le x y).trans ?_
  refine (add_le_add (le_max_left (v.1 x) (v.1 y)) (le_max_right (v.1 x) (v.1 y))).trans ?_
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right h₂ (le_max_of_le_left (v.1.nonneg _))

theorem MarkedCurveEquations.envelope (h : MarkedCurveEquations a g₂ g₃ t xp xm)
    {H : ℝ} (hb : jointEnvelope (markedCurveInputs a g₂ g₃ t xp xm) H) :
    jointEnvelope (markedCurveOutputs a) (4 * H) := by
  obtain ⟨f,g,hf,hg,h₁,h₂,hc⟩ := hb
  refine ⟨fun v => 4 * f v,fun v => 4 * g v,fun v => mul_nonneg (by norm_num) (hf v),
    fun v => mul_nonneg (by norm_num) (hg v),fun v => h.finite v _ (hf v) (h₁ v),?_,?_⟩
  · intro v z hz
    rw [InfinitePlace.norm_embedding_eq]
    exact h.infinite v _ (hg v) (fun x hx => by
      rw [← InfinitePlace.norm_embedding_eq]
      exact h₂ v x hx) z hz
  · intro s
    have four (x : ℝ) : 4*x = x+x+(x+x) := by ring
    simp only [four, coefficientCost_add]
    exact add_le_add (add_le_add (hc s) (hc s)) (add_le_add (hc s) (hc s))

#print axioms MarkedCurveEquations.envelope
end Q484.HeightFull

