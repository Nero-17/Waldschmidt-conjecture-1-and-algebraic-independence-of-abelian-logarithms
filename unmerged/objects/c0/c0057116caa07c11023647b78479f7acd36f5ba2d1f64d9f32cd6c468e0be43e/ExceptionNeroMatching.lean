import Q484.Crystal.ExceptionNeroWeightedInsert
namespace Q484.Crystal
variable {K I Ω : Type} [Field K] [DecidableEq I]

/-- A matching records its free slots and the product of its alternating
edges. Both are shared before evaluating the physical row parameters. -/
inductive NeroMatching (δ : I → I → Ω → K) (T : Finset I) :
    Finset I → (Ω → K) → Prop
  | start : NeroMatching δ T T 1
  | pair {s : Finset I} {w : Ω → K} (i k : I)
      (hi : i ∉ s) (hk : k ∉ s) (hne : i ≠ k)
      (prev : NeroMatching δ T (insert i (insert k s)) w) :
      NeroMatching δ T s (δ i k * w)

theorem exceptionNeroMatching [CharZero K] (a b : I → Ω → K) (δ : I → I → Ω → K)
    (hd : ∀ i k g, a i g * b k g - b i g * a k g = δ i k g)
    (S : Submodule K (Ω → K)) (T : Finset I) (sel : I → Bool)
    (h : ∀ s w, NeroMatching δ T s w → ∀ j, neroCoeff a b s j * w ∈ S) :
    (∏ i ∈ T, if sel i then a i else b i) ∈ S := by
  let f := fun i => if sel i then a i else b i
  have aux (u s : Finset I) (w : Ω → K) (dis : Disjoint u s)
      (reach : NeroMatching δ T (u ∪ s) w) (j : ℕ) :
      neroCoeff a b s j * (w * ∏ i ∈ u, f i) ∈ S := by
    induction u using Finset.induction_on generalizing s w j with
    | empty =>
      rw [Finset.empty_union] at reach
      simpa using h s w reach j
    | @insert i u hi ih =>
      have his : i ∉ s := fun hs => Finset.disjoint_left.mp dis (Finset.mem_insert_self i u) hs
      have hu : Disjoint u s := Finset.disjoint_left.mpr fun _ hk =>
        Finset.disjoint_left.mp dis (Finset.mem_insert_of_mem hk)
      have up (l : ℕ) : neroCoeff a b (insert i s) l * (w * ∏ r ∈ u, f r) ∈ S := by
        apply ih
        · exact Finset.disjoint_insert_right.mpr ⟨hi,hu⟩
        · rw [show u ∪ insert i s = insert i u ∪ s by ext; simp <;> tauto]
          exact reach
      have low (k : I) (hk : k ∈ s) (l : ℕ) :
          neroCoeff a b (s.erase k) l * (δ i k * (w * ∏ r ∈ u, f r)) ∈ S := by
        rw [← mul_assoc (δ i k)]
        apply ih
        · exact hu.mono_right (Finset.erase_subset _ _)
        · apply NeroMatching.pair
          · simp [hi, his]
          · simp [Finset.disjoint_right.mp hu hk]
          · exact fun e => his (e.symm ▸ hk)
          · rw [show insert i (insert k (u ∪ s.erase k)) = insert i u ∪ s by
              rw [← Finset.union_insert, Finset.insert_erase hk]
              ext; simp <;> tauto]
            exact reach
      have both := exceptionNeroWeightedInsert a b δ hd S (w * ∏ r ∈ u, f r)
        i s his (by exact_mod_cast Nat.succ_ne_zero s.card) up low j
      rw [Finset.prod_insert hi, mul_left_comm w, ← mul_assoc, mul_comm _ (f i)]
      unfold f
      split
      · exact both.1
      · exact both.2
  have hz : neroCoeff a b ∅ 0 = 1 := by funext g; simp [neroCoeff]
  have out := aux T ∅ 1 (by simp) (by rw [Finset.union_empty]; exact .start) 0
  simpa only [hz, one_mul] using out

#print axioms exceptionNeroMatching
end Q484.Crystal


