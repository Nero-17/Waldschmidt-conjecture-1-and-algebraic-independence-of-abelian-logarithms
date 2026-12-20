import Q484.HeightFull.MarkedUnitNormalize

namespace Q484.Height.MarkedUnit
variable {G J : Type*} [AddCommGroup G]

def markedSupport (P : J → G) : Set G :=
  insert 0 (Set.range P ∪ Set.range (fun j => -P j))

def Separated (S : Set G) (a : Fin 4 → G) : Prop :=
  ∀ y i j, y - a i ∈ S → y - a j ∈ S → i = j

private theorem avoidOne {S : Set G} {a : Fin 4 → G} (h : Separated S a) (y : G) :
    ∃ i, ∀ j, j ≠ i → y - a j ∉ S := by
  by_cases he : ∃ i, y - a i ∈ S
  · obtain ⟨i,hi⟩ := he
    exact ⟨i, fun j hj u => hj (h y j i u hi)⟩
  exact ⟨0, fun j _ u => he ⟨j,u⟩⟩

theorem marked_cover_choice [Finite J] (P : J → G) (A : G) (hA : addOrderOf A = 0) :
    ∃ n : Fin 4 → ℕ, let a := fun k => n k • A
      Separated (markedSupport P) a ∧ Separated (markedSupport P) (fun k => a k + a k) ∧
      ∀ y w, ∃ k, y - a k ∉ markedSupport P ∧ w - a k ∉ markedSupport P ∧
        y + w - (a k + a k) ∉ markedSupport P := by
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
  have hf : (markedSupport P).Finite :=
    ((Set.finite_range P).union (Set.finite_range (fun j => -P j))).insert 0
  obtain ⟨B,hB⟩ := ((hf.image2 (fun x y => x - y) hf).preimage inj.injOn).bddAbove
  have sep (d : ℕ) (hd : B < d) : Separated (markedSupport P) (fun i => (i.val * d) • A) := by
    have le (y : G) (i j : Fin 4) (hi : y - (i.val * d) • A ∈ markedSupport P)
        (hj : y - (j.val * d) • A ∈ markedSupport P) : i ≤ j := by
      by_contra! h
      have big : j.val * d + d ≤ i.val * d := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ h
      have small : i.val * d - j.val * d ≤ B := by
        apply hB
        refine ⟨_,hj,_,hi,?_⟩
        change y - (j.val * d) • A - (y - (i.val * d) • A) = (i.val * d - j.val * d) • A
        rw [diff (m := i.val * d) (n := j.val * d) (by omega)]
        abel
      omega
    exact fun y i j hi hj => le_antisymm (le y i j hi hj) (le y j i hj hi)
  let a := fun i : Fin 4 => (i.val * (B+1)) • A
  have h₁ : Separated (markedSupport P) a := sep (B+1) (by omega)
  have h₂ : Separated (markedSupport P) (fun i => a i + a i) := by
    simpa only [a, Nat.mul_add, add_nsmul] using sep ((B+1)+(B+1)) (by omega)
  refine ⟨fun i => i.val * (B+1),h₁,h₂,?_⟩
  intro y w
  obtain ⟨i,hi⟩ := avoidOne h₁ y
  obtain ⟨j,hj⟩ := avoidOne h₁ w
  obtain ⟨k,hk⟩ := avoidOne h₂ (y+w)
  have ex : ∃ l : Fin 4, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
    exact (by decide : ∀ i j k : Fin 4, ∃ l : Fin 4, l ≠ i ∧ l ≠ j ∧ l ≠ k) i j k
  obtain ⟨l,u,v,t⟩ := ex
  exact ⟨l,hi l u,hj l v,hk l t⟩

#print axioms marked_cover_choice
end Q484.Height.MarkedUnit
