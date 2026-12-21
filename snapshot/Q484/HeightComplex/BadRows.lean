import Q484.Compression.Columns

namespace Q484.Height

/-- The translates can vary with the numerator and with all remaining
coordinates. Each of the two period coordinates has its own short list. -/
theorem bad_elliptic_grid {I X : Type*} [Fintype I] [Fintype X] {N : ℕ}
    (e : I ≃ X × (Fin N × Fin N))
    (u v : X → Finset (Fin N)) {a : ℝ}
    (hu : ∀ x, ((u x).card : ℝ) ≤ a * N)
    (hv : ∀ x, ((v x).card : ℝ) ≤ a * N)
    (P : I → Prop)
    (hp : ∀ i, P i → (e i).2.1 ∈ u (e i).1 ∧ (e i).2.2 ∈ v (e i).1) :
    ∃ s : Finset I, (s.card : ℝ) ≤ a^2 * Fintype.card I ∧ ∀ i, P i → i ∈ s := by
  classical
  let f (x : X) : Fin N × Fin N ↪ I :=
    ⟨fun y => e.symm (x,y), fun _ _ h => congrArg Prod.snd (e.symm.injective h)⟩
  let t (x : X) := ((u x) ×ˢ (v x)).map (f x)
  refine ⟨Finset.univ.biUnion t, ?_, ?_⟩
  · calc
      _ ≤ ∑ x : X, ((t x).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le :
          (Finset.univ.biUnion t).card ≤ ∑ x : X, (t x).card)
      _ ≤ ∑ _x : X, (a * N) * (a * N) := by
        apply Finset.sum_le_sum
        intro x _
        simp only [t, Finset.card_map, Finset.card_product, Nat.cast_mul]
        exact mul_le_mul (hu x) (hv x) (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (hu x))
      _ = _ := by
        rw [Fintype.card_congr e]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
          Fintype.card_fin, Nat.cast_mul]
        ring
  · intro i hi
    exact Finset.mem_biUnion.mpr ⟨(e i).1, Finset.mem_univ _, Finset.mem_map.mpr
      ⟨(e i).2, Finset.mem_product.mpr (hp i hi), e.symm_apply_apply i⟩⟩

/-- One exceptional set per embedding, shared by all letters. The boundary
strip is charged only once. The perturbation variable parametrizes the
complex ball in the algebraic frame. -/
theorem bad_rows_complex {V I J D Z : Type*} [Fintype I] [Fintype J]
    [PseudoMetricSpace D] [PseudoMetricSpace Z]
    (center : D) (z : V → J → I → D → Z) (pole : V → J → Z)
    (boundary : V → Finset I) (tube : V → J → Finset I)
    {a b ε c L : ℝ} (hc : 0 < c) (he : 0 < ε) (hL : 0 ≤ L) (hlc : L*c ≤ 4)
    (hb : ∀ v, ((boundary v).card : ℝ) ≤ b * Fintype.card I)
    (ht : ∀ v j, ((tube v j).card : ℝ) ≤ a^2 * Fintype.card I)
    (sep : ∀ v j i, i ∉ tube v j → 8*ε ≤ dist (z v j i center) (pole v j))
    (lip : ∀ v j i, i ∉ boundary v → ∀ y ∈ Metric.closedBall center (c*ε),
      dist (z v j i center) (z v j i y) ≤ L * dist y center) :
    0 < c*ε ∧ ∃ bad : V → Finset I, ∀ v,
      ((bad v).card : ℝ) ≤ (b + Fintype.card J * a^2) * Fintype.card I ∧
      ∀ i ∉ bad v, i ∉ boundary v ∧ ∀ j y, y ∈ Metric.closedBall center (c*ε) →
        4*ε ≤ dist (z v j i y) (pole v j) := by
  classical
  refine ⟨mul_pos hc he, fun v => boundary v ∪ Finset.univ.biUnion (tube v), ?_⟩
  intro v
  constructor
  · calc
      _ ≤ ((boundary v).card : ℝ) + ((Finset.univ.biUnion (tube v)).card : ℝ) := by
        exact_mod_cast Finset.card_union_le (boundary v) (Finset.univ.biUnion (tube v))
      _ ≤ b * Fintype.card I + ∑ j : J, ((tube v j).card : ℝ) := by
        refine add_le_add (hb v) ?_
        exact_mod_cast (Finset.card_biUnion_le :
          (Finset.univ.biUnion (tube v)).card ≤ ∑ j : J, (tube v j).card)
      _ ≤ b * Fintype.card I + ∑ _j : J, a^2 * Fintype.card I :=
        add_le_add le_rfl (Finset.sum_le_sum fun j _ => ht v j)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · intro i hi
    have hbi : i ∉ boundary v := fun h => hi (Finset.mem_union.mpr (.inl h))
    refine ⟨hbi, ?_⟩
    intro j y hy
    have hti : i ∉ tube v j := fun h => hi (Finset.mem_union.mpr
      (.inr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩)))
    have h := (lip v j i hbi y hy).trans (mul_le_mul_of_nonneg_left
      (Metric.mem_closedBall.mp hy) hL)
    rw [← mul_assoc] at h
    have h' := h.trans (mul_le_mul_of_nonneg_right hlc he.le)
    linarith only [h', sep v j i hti, dist_triangle (z v j i center) (z v j i y) (pole v j)]

/-- Pull back through the labeling of the output rows with their jet copies. -/
theorem bad_rows_rank {I Y T W : Type*} [Fintype I] [Fintype Y] [Fintype T]
    [Fintype W] (e : Y ≃ I × T) (bad : Finset I) {δ : ℝ}
    (hbad : (bad.card : ℝ) ≤ δ * Fintype.card I)
    (A B : Matrix Y W ℂ) (agree : ∀ y, (e y).1 ∉ bad → ∀ w, A y w = B y w) :
    ((A-B).rank : ℝ) ≤ δ * Fintype.card Y := by
  classical
  let s := (bad ×ˢ (Finset.univ (α := T))).map e.symm.toEmbedding
  have hr : (A.transpose - B.transpose).rank ≤ s.card := by
    apply Q484.Compression.rank_sub_le_bad_card
    intro y hy
    exact agree y fun h => hy (Finset.mem_map.mpr ⟨e y, Finset.mem_product.mpr
      ⟨h, Finset.mem_univ _⟩, e.symm_apply_apply y⟩)
  rw [← Matrix.transpose_sub, Matrix.rank_transpose] at hr
  calc
    _ ≤ (s.card : ℝ) := by exact_mod_cast hr
    _ = (bad.card : ℝ) * Fintype.card T := by simp [s]
    _ ≤ δ * Fintype.card I * Fintype.card T := mul_le_mul_of_nonneg_right hbad (Nat.cast_nonneg _)
    _ = _ := by rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, mul_assoc]

end Q484.Height
