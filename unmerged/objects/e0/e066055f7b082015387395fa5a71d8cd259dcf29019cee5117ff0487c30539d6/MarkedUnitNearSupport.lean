import Q484.HeightFull.MarkedUnitCoverChoice

namespace Q484.Height.MarkedUnit
variable {B : Type*} [AddCommGroup B]

def nearGaps (d : Fin 4 → B) : Set B :=
  (Set.range (fun p : Fin 4 × Fin 4 => d p.1 - d p.2) ∪
   Set.range (fun p : Fin 4 × Fin 4 => d p.1 + d p.1 - (d p.2 + d p.2))) \ {0}

theorem nearGaps_finite (d : Fin 4 → B) : (nearGaps d).Finite :=
  ((Set.finite_range _).union (Set.finite_range _)).diff _

theorem nearGaps_nonzero (d : Fin 4 → B) : 0 ∉ nearGaps d :=
  fun h => h.2 rfl

theorem marked_unit_near_support (d : Fin 4 → B) (hd : Function.Injective d)
    (hd₂ : Function.Injective (fun i => d i + d i)) (near : B → Set B)
    (sep : ∀ z u v, u ∈ near z → v ∈ near z → u - v ∉ nearGaps d)
    (x y : B) :
    ∃ k, d k ∉ near x ∧ d k ∉ near y ∧ d k + d k ∉ near (x+y) := by
  classical
  have avoid (f : Fin 4 → B) (hf : Function.Injective f)
      (gap : ∀ i j, i ≠ j → f i - f j ∈ nearGaps d) (z : B) :
      ∃ i, ∀ j, j ≠ i → f j ∉ near z := by
    by_cases he : ∃ i, f i ∈ near z
    · obtain ⟨i,hi⟩ := he
      exact ⟨i,fun j hj h => sep z _ _ h hi (gap j i hj)⟩
    exact ⟨0,fun j _ h => he ⟨j,h⟩⟩
  have one := avoid d hd (fun i j h =>
    ⟨Or.inl ⟨(i,j),rfl⟩,fun e => h (hd (sub_eq_zero.mp e))⟩)
  obtain ⟨i,hi⟩ := one x
  obtain ⟨j,hj⟩ := one y
  obtain ⟨k,hk⟩ := avoid _ hd₂ (fun i j h =>
    ⟨Or.inr ⟨(i,j),rfl⟩,fun e => h (hd₂ (sub_eq_zero.mp e))⟩) (x+y)
  obtain ⟨l,u,v,t⟩ := (by decide : ∀ i j k : Fin 4,
    ∃ l : Fin 4, l ≠ i ∧ l ≠ j ∧ l ≠ k) i j k
  exact ⟨l,hi l u,hj l v,hk l t⟩

theorem marked_unit_near_multiples (A : B) (hA : addOrderOf A = 0)
    (n : Fin 4 → ℕ) (hn : Function.Injective n) (near : B → Set B)
    (sep : ∀ z u v, u ∈ near z → v ∈ near z → u - v ∉ nearGaps (fun k => n k • A))
    (x y : B) :
    ∃ k, let d := n k • A
         d ∉ near x ∧ d ∉ near y ∧ d + d ∉ near (x+y) := by
  have inj : Function.Injective (fun n : ℕ => n • A) := by
    have le (m n : ℕ) (h : m • A = n • A) : m ≤ n := by
      by_contra! hn'
      have hz : (m-n) • A = 0 := by
        apply add_right_cancel (b := n • A)
        rw [← add_nsmul, Nat.sub_add_cancel hn'.le, zero_add, h]
      have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
      rw [hA, zero_dvd_iff] at hd
      omega
    exact fun m n h => le_antisymm (le m n h) (le n m h.symm)
  apply marked_unit_near_support (fun k => n k • A) (inj.comp hn) _ near sep x y
  intro i j h
  dsimp only at h
  rw [← add_nsmul, ← add_nsmul] at h
  have he : n i + n i = n j + n j := inj h
  exact hn (by omega)

#print axioms marked_unit_near_multiples
end Q484.Height.MarkedUnit
