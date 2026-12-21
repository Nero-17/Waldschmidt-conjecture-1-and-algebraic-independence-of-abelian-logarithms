import Q484.Crystal.ExceptionNeroFixedPair

namespace Q484.Crystal

theorem exceptionNeroFixedMode {L D I H : Type} [Field L] [CharZero L]
    [Fintype D] [DecidableEq D] {N : ℕ} {m : D → ℕ}
    (e : (Σ a, Fin (m a)) ≃ Fin N) (tag : ∀ a, Fin (m a) → Fin 4)
    (port : D → I) (bar : L ≃+* L) (hb : ∀ x, bar (bar x) = x)
    (w : L) (hw : w^2 = -3) (hbar : bar w = -w)
    (G : H → I → Matrix (Fin 2) (Fin 2) L) (r : Fin N → Fin 2)
    (k : H → H) (hk : ∀ h i, G (k h) i =
      (!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) L) * (G h i).map bar)
    (B : Submodule L (H → L))
    (stable : ∀ f ∈ B, (fun h => bar (f (k h))) ∈ B) :
    let p := neroConcreteNormalize (neroConcreteP w)
    let q := neroConcreteNormalize (neroConcreteQ w)
    let F := neroModeTest e p q tag port G r
    let M := neroModeTest e q (fun i => (-(p i).1,-(p i).2)) tag port G r
    let P := (2 : L)⁻¹ • (F + M)
    let Q := (2 * w)⁻¹ • (F - M)
    LinearMap.range F ≤ B →
    (∀ x h, bar (P x (k h)) = P (bar ∘ x) h) ∧
    (∀ x h, bar (Q x (k h)) = Q (bar ∘ x) h) ∧
    (∀ x, P x + Q (w • x) = F x) ∧
    LinearMap.range F ≤ LinearMap.range (P.coprod Q) ∧
    LinearMap.range (P.coprod Q) ≤ B := by
  intro p q F M P Q inside
  have wn : w ≠ 0 := by
    intro z
    rw [z] at hw
    norm_num at hw
  refine exceptionNeroFixedPair bar hb w wn hbar k F M ?_ ?_ B stable inside
  · intro x h
    have hm := exceptionNeroModeMate e tag port bar hb w hw hbar G r x h
    simp only [F, M, p, q, neroModeTest, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply, hk] at hm ⊢
    exact hm
  · intro x h
    have twice (i : I) : G (k (k h)) i = -G h i := by
      rw [hk, hk]
      ext a b
      fin_cases a <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hb]
    simp only [F, neroModeTest, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, twice, mul_neg, Matrix.neg_apply]
    refine Finset.sum_congr rfl fun u _ => congrArg (fun z => z * x u) ?_
    refine Finset.prod_congr rfl fun a _ => ?_
    have ev : Even (m a) := by
      have split := Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (fun j => (u a).val j = 0)
      have neg : (fun j => (u a).val j ≠ 0) = (fun j => (u a).val j = 1) := by
        funext j
        apply propext
        generalize (u a).val j = t
        fin_cases t <;> decide
      simp only [neg, (u a).property, Finset.card_univ, Fintype.card_fin] at split
      exact ⟨_, split.symm⟩
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, ev.neg_one_pow, one_mul]

#print axioms exceptionNeroFixedMode
end Q484.Crystal
