import Q484.HeightFull.MarkedUnitCoverChoice

namespace Q484.Height.MarkedUnit
variable {G : Type*} [AddCommGroup G]

theorem separated_window (T : Set G) (hT : T.Finite) (A : G) (hA : addOrderOf A = 0)
    (a b c : G) :
    ∃ r : ℕ, 0 < r ∧ let d := fun k : Fin 4 => ((k.val+1)*r) • A
      Separated T d ∧ Separated T (fun k => d k + d k) ∧
      ∀ k, a - d k ∉ T ∧ b - d k ∉ T ∧ c - (d k + d k) ∉ T := by
  classical
  have diff {m n : ℕ} (h : n ≤ m) : (m-n) • A = m • A - n • A := by
    rw [eq_sub_iff_add_eq, ← add_nsmul, Nat.sub_add_cancel h]
  have inj : Function.Injective (fun n : ℕ => n • A) := by
    have le (m n : ℕ) (h : m • A = n • A) : m ≤ n := by
      by_contra! hn
      have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
        (show (m-n) • A = 0 by rw [diff hn.le, h, sub_self])
      rw [hA, zero_dvd_iff] at hd
      omega
    exact fun m n h => le_antisymm (le m n h) (le n m h.symm)
  have hf := ((hT.insert c).insert b).insert a
  obtain ⟨B,hB⟩ := ((hf.image2 (fun x y => x - y) hf).preimage inj.injOn).bddAbove
  have sep (d : ℕ) (hd : B < d) : Separated T (fun i => ((i.val+1) * d) • A) := by
    have le (y : G) (i j : Fin 4) (hi : y - ((i.val+1) * d) • A ∈ T)
        (hj : y - ((j.val+1) * d) • A ∈ T) : i ≤ j := by
      by_contra! h
      have big : (j.val+1) * d + d ≤ (i.val+1) * d := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (Nat.succ_le_succ h)
      have small : (i.val+1) * d - (j.val+1) * d ≤ B := by
        apply hB
        refine ⟨_,Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hj)),_,Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hi)),?_⟩
        change y - ((j.val+1) * d) • A - (y - ((i.val+1) * d) • A) = ((i.val+1) * d - (j.val+1) * d) • A
        rw [diff (m := (i.val+1) * d) (n := (j.val+1) * d) (by omega)]
        abel
      omega
    exact fun y i j hi hj => le_antisymm (le y i j hi hj) (le y j i hj hi)
  have avoid (x : G) (hx : x ∈ insert a (insert b (insert c T))) (m : ℕ) (hm : B < m) :
      x - m • A ∉ T := by
    intro h
    apply Nat.not_le_of_lt hm
    apply hB
    refine ⟨x,hx,_,Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h)),?_⟩
    change x - (x - m • A) = m • A
    abel
  let d := fun i : Fin 4 => ((i.val+1) * (B+1)) • A
  have h₁ : Separated T d := sep (B+1) (by omega)
  have h₂ : Separated T (fun i => d i + d i) := by
    simpa only [d, Nat.mul_add, add_nsmul] using sep ((B+1)+(B+1)) (by omega)
  refine ⟨B+1,by omega,h₁,h₂,?_⟩
  intro k
  have big : B < (k.val+1)*(B+1) := by rw [Nat.succ_mul]; omega
  refine ⟨avoid a (by simp) _ big, avoid b (by simp) _ big, ?_⟩
  change c - (d k + d k) ∉ T
  unfold d
  rw [← add_nsmul]
  exact avoid c (by simp) _ (by omega)

#print axioms separated_window
end Q484.Height.MarkedUnit
