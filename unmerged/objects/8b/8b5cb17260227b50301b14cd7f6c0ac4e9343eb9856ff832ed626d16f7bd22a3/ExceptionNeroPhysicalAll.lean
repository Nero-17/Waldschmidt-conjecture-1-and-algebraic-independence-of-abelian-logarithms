import Q484.Crystal.ExceptionNeroPhysicalInsert
namespace Q484.Crystal
variable {K I Ω : Type} [Field K] [CharZero K] [DecidableEq I]

theorem exceptionNeroPhysicalAll (a b : I → Ω → K) (δ : I → I → K)
    (hd : ∀ i k g, a i g * b k g - b i g * a k g = δ i k)
    (S : Submodule K (Ω → K)) (T : Finset I) (sel : I → Bool)
    (h : ∀ s : Finset I, s ⊆ T → s.card % 2 = T.card % 2 → ∀ j, neroCoeff a b s j ∈ S) :
    (∏ i ∈ T, if sel i then a i else b i) ∈ S := by
  let f := fun i => if sel i then a i else b i
  have aux (u s : Finset I) (dis : Disjoint u s) (sub : u ∪ s ⊆ T)
      (par : (u.card + s.card) % 2 = T.card % 2) (j : ℕ) :
      neroCoeff a b s j * (∏ i ∈ u, f i) ∈ S := by
    induction u using Finset.induction_on generalizing s j with
    | empty =>
      simp only [Finset.empty_union] at sub
      simp only [Finset.card_empty, zero_add] at par
      simpa using h s sub par j
    | @insert i u hi ih =>
      rw [Finset.card_insert_of_notMem hi] at par
      have his : i ∉ s := fun hs => Finset.disjoint_left.mp dis (Finset.mem_insert_self i u) hs
      have up (l : ℕ) : neroCoeff a b (insert i s) l * (∏ r ∈ u, f r) ∈ S := by
        apply ih
        · rw [Finset.disjoint_left] at dis ⊢
          intro k hk hks
          rcases Finset.mem_insert.mp hks with rfl | hs
          · exact hi hk
          exact dis (Finset.mem_insert_of_mem hk) hs
        · intro k hk
          apply sub
          simp only [Finset.mem_union, Finset.mem_insert] at hk ⊢
          tauto
        · rw [Finset.card_insert_of_notMem his]
          omega
      have low (k : I) (hk : k ∈ s) (l : ℕ) :
          neroCoeff a b (s.erase k) l * (∏ r ∈ u, f r) ∈ S := by
        apply ih
        · exact dis.mono (Finset.subset_insert i u) (Finset.erase_subset k s)
        · exact (Finset.union_subset_union (Finset.subset_insert i u) (Finset.erase_subset k s)).trans sub
        · rw [Finset.card_erase_of_mem hk]
          have := Finset.card_pos.mpr ⟨k,hk⟩
          omega
      have main := exceptionNeroPhysicalInsert a b δ hd S (∏ r ∈ u, f r) i s his
        (by exact_mod_cast Nat.succ_ne_zero s.card) up low j
      rw [Finset.prod_insert hi, ← mul_assoc, mul_comm (neroCoeff a b s j)]
      change (if sel i then a i else b i) * neroCoeff a b s j * _ ∈ S
      split
      · exact main.1
      · exact main.2
  have e : neroCoeff a b ∅ 0 = 1 := by
    funext g
    simp [neroCoeff]
  simpa only [e, one_mul] using aux T ∅ (by simp) (by simp) (by simp) 0

#print axioms exceptionNeroPhysicalAll
end Q484.Crystal
