import Q484.HeightFull.MarkedUnitCoverChoice

namespace Q484.Height.MarkedUnit
variable {G J : Type*} [AddCommGroup G]

theorem marked_unit_support [Finite J] (P : J → G) (A : G) (hA : addOrderOf A = 0)
    (a b c : G) :
    ∃ n : Fin 4 → ℕ, ∀ y w : G, ∃ k : Fin 4, let d := n k • A
      y - d ∉ markedSupport P ∧ w - d ∉ markedSupport P ∧
      y + w - (d + d) ∉ markedSupport P ∧ d - a ∉ markedSupport P ∧
      d - b ∉ markedSupport P ∧ d + d - c ∉ markedSupport P := by
  have inj : Function.Injective (fun n : ℕ => n • A) := by
    have le (m n : ℕ) (h : m • A = n • A) : m ≤ n := by
      by_contra! hn
      have hz : (m-n) • A = 0 := by
        apply add_right_cancel (b := n • A)
        rw [← add_nsmul, Nat.sub_add_cancel hn.le, zero_add, h]
      have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
      rw [hA, zero_dvd_iff] at hd
      omega
    exact fun m n h => le_antisymm (le m n h) (le n m h.symm)
  have hf : (markedSupport P).Finite :=
    ((Set.finite_range P).union (Set.finite_range (fun j => -P j))).insert 0
  have bound (x : G) : ∃ B : ℕ, ∀ m : ℕ, B < m → m • A - x ∉ markedSupport P := by
    obtain ⟨B,hB⟩ := ((hf.image (fun s => s + x)).preimage inj.injOn).bddAbove
    exact ⟨B, fun m hm he => (not_le.mpr hm) (hB (show m • A ∈
      (fun s => s + x) '' markedSupport P from ⟨_,he,sub_add_cancel _ _⟩))⟩
  obtain ⟨u,hu⟩ := bound a
  obtain ⟨v,hv⟩ := bound b
  obtain ⟨r,hr⟩ := bound c
  obtain ⟨n,_,_,pick⟩ := marked_cover_choice P A hA
  let t := u + v + r + 1
  refine ⟨fun k => t + n k, ?_⟩
  intro y w
  obtain ⟨k,hy,hw,hs⟩ := pick (y - t • A) (w - t • A)
  refine ⟨k,?_,?_,?_,hu _ (by dsimp [t]; omega),hv _ (by dsimp [t]; omega),?_⟩
  · rwa [add_nsmul, ← sub_sub]
  · rwa [add_nsmul, ← sub_sub]
  · rw [add_nsmul, show y + w - (t • A + n k • A + (t • A + n k • A)) =
        y - t • A + (w - t • A) - (n k • A + n k • A) by abel]
    exact hs
  · rw [← add_nsmul]
    exact hr _ (by dsimp [t]; omega)

#print axioms marked_unit_support
end Q484.Height.MarkedUnit

namespace Q484.Height.MarkedUnit
variable {G J : Type*} [AddCommGroup G]

theorem markedSupport_neg (P : J → G) (x : G) :
    -x ∈ markedSupport P ↔ x ∈ markedSupport P := by
  have step (y : G) (h : y ∈ markedSupport P) : -y ∈ markedSupport P := by
    rcases h with h | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact Or.inl (by rw [h, neg_zero])
    · exact Or.inr (Or.inr ⟨j,rfl⟩)
    · exact Or.inr (Or.inl ⟨j,(neg_neg _).symm⟩)
  exact ⟨fun h => by simpa only [neg_neg] using step _ h, step x⟩

def avoidsPair (P : J → G) (u v : G) : Prop :=
  u ∉ markedSupport P ∧ v ∉ markedSupport P ∧ u + v ∉ markedSupport P

theorem marked_unit_four_pairs [Finite J] (P : J → G) (A : G) (hA : addOrderOf A = 0)
    (a b c : G) :
    ∃ n : Fin 4 → ℕ, ∀ x y : G, x - a ∉ markedSupport P → y - b ∉ markedSupport P →
      x + y - c ∉ markedSupport P → ∃ k : Fin 4, let d := n k • A
        avoidsPair P (a - d) (x - a) ∧ avoidsPair P (b - d) (y - b) ∧
        avoidsPair P (x - d) (y - d) ∧ avoidsPair P (c - (d + d)) (x + y - c) := by
  obtain ⟨n,pick⟩ := marked_unit_support P A hA a b c
  refine ⟨n, ?_⟩
  intro x y ha hb hc
  obtain ⟨k,hx,hy,hs,hda,hdb,hdc⟩ := pick x y
  let d := n k • A
  have rev (u v : G) (h : u - v ∉ markedSupport P) : v - u ∉ markedSupport P := by
    rw [← markedSupport_neg, neg_sub]
    exact h
  refine ⟨k,⟨rev _ _ hda,ha,?_⟩,⟨rev _ _ hdb,hb,?_⟩,⟨hx,hy,?_⟩,rev _ _ hdc,hc,?_⟩
  · change _ ∉ markedSupport P; rwa [show a - d + (x - a) = x - d by abel]
  · change _ ∉ markedSupport P; rwa [show b - d + (y - b) = y - d by abel]
  · change _ ∉ markedSupport P; rwa [show x - d + (y - d) = x + y - (d + d) by abel]
  · change _ ∉ markedSupport P; rwa [show c - (d + d) + (x + y - c) = x + y - (d + d) by abel]

#print axioms markedSupport_neg
#print axioms marked_unit_four_pairs
end Q484.Height.MarkedUnit

