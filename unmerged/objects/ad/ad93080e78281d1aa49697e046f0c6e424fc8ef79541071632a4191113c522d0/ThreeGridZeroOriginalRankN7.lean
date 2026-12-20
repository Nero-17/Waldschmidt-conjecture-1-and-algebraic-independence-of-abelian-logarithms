import Q484.MixedFull.ProductJet
import Q484.MovingCompare.RowSplit
namespace Q484.Crystal.NeroFirstCopy
open Q484.Mixed Q484.Smooth Q484.MovingCompare Q484.Arch Q484.Local
open scoped Classical
variable {K G V Ω : Type} [Field K] [Fintype G] [DecidableEq G]
  {F : V → Type} [∀ v, Field (F v)] {d J : ℕ}

theorem threeGridZeroOriginalRowsN7
    (embed : ∀ v, K →+* F v)
    (left : Ω → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (original : ∀ v, Ω → Matrix (JetIndex d J × G) (JetIndex d J × G) (F v))
    (bad : V → Finset G) {c : ℕ} (count : ∀ v, (bad v).card ≤ c)
    (same : ∀ v u y, y ∉ bad v → ∀ a j, embed v (left u (a,y) j) = original v u (a,y) j) :
    ∀ v u, ((left u).map (embed v) - original v u).rank ≤ Fintype.card (JetIndex d J) * c := by
  intro v u
  refine (rank_rows ((Finset.univ : Finset (JetIndex d J)) ×ˢ bad v) _ ?_).trans ?_
  · intro i hi j
    have hy : i.2 ∉ bad v := fun h => hi (Finset.mem_product.mpr ⟨Finset.mem_univ _,h⟩)
    rw [Matrix.sub_apply,Matrix.map_apply]
    exact sub_eq_zero.mpr (same v u i.2 hy i.1 j)
  · rw [Finset.card_product,Finset.card_univ]
    exact Nat.mul_le_mul_left _ (count v)

theorem threeGridZeroOriginalBudgetN7 {c r fee : ℕ}
    (bound : c * r^31 ≤ fee * Fintype.card G) :
    (Fintype.card (JetIndex d J) * c) * r^31 ≤ fee * Fintype.card (JetIndex d J × G) := by
  rw [Fintype.card_prod,mul_assoc,mul_left_comm fee]
  exact Nat.mul_le_mul_left _ bound

theorem threeGridZeroOriginalRankN7 (embed : ∀ v, K →+* F v)
    (a : Ω → G → (Fin d → ℕ) → K) (b : ∀ v, Ω → G → (Fin d → ℕ) → F v)
    (bad : V → Finset G) {c : ℕ} (count : ∀ v, (bad v).card ≤ c)
    (same : ∀ v u y, y ∉ bad v → ∀ j : Fin d → ℕ, (∑ t, j t) ≤ J →
      embed v (a u y j) = b v u y j) :
    ∀ v u, ((productJet J (a u)).map (embed v) - productJet J (b v u)).rank ≤
      Fintype.card (JetIndex d J) * c := by
  refine threeGridZeroOriginalRowsN7 embed (fun u => productJet J (a u))
    (fun v u => productJet J (b v u)) bad count ?_
  intro v u y hy i j
  simp only [productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk,
    Equiv.Perm.one_apply]
  have branch {p : Prop} [dec : Decidable p] (x : K) (z : F v)
      (h : p → embed v x = z) :
      embed v (if p then x else 0) = (if p then z else 0) := by
    by_cases hp : p
    · simpa [hp] using h hp
    · simp [hp]
  apply @branch
  intro he
  have hj : j.2 ∉ bad v := he.1 ▸ hy
  apply same v u _ hj
  refine (Finset.sum_le_sum (fun t _ => Nat.sub_le (i.val t) (j.1.val t))).trans ?_
  exact (Nat.le_succ _).trans i.property
#print axioms threeGridZeroOriginalRowsN7
#print axioms threeGridZeroOriginalRankN7
#print axioms threeGridZeroOriginalBudgetN7
end Q484.Crystal.NeroFirstCopy


