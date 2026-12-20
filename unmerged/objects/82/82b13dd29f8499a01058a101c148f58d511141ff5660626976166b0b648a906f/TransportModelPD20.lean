import Mathlib

namespace Q484.CrystalFull
universe u v w

theorem modelPD20 {A : Type u} [CommRing A] {ι : Type v} {S : ι → Type w}
    [∀ i, CommRing (S i)] (f : ∀ i, A →+* S i)
    (sep : ∀ x y, (∀ i, f i x = f i y) → x = y)
    (M : ∀ i, Ideal (S i)) (e : ∀ i, DividedPowers (M i)) (J : Ideal A)
    (mem : ∀ x, x ∈ J ↔ ∀ i, f i x ∈ M i)
    (dp : ∀ n : ℕ, ∀ x ∈ J, ∃ y, ∀ i, f i y = (e i).dpow n (f i x)) :
    ∃ d : DividedPowers J, ∀ i, d.IsDPMorphism (e i) (f i) := by
  classical
  let γ (n : ℕ) (x : A) := if hx : x ∈ J then (dp n x hx).choose else 0
  have val (i : ι) (n : ℕ) {x : A} (hx : x ∈ J) :
      f i (γ n x) = (e i).dpow n (f i x) := by
    rw [show γ n x = (dp n x hx).choose from dite_eq_left hx]
    exact (dp n x hx).choose_spec i
  have inside {n : ℕ} {x : A} (hn : n ≠ 0) (hx : x ∈ J) : γ n x ∈ J := by
    apply (mem _).mpr
    intro i
    rw [val i n hx]
    exact (e i).dpow_mem hn ((mem x).mp hx i)
  let d : DividedPowers J := {
    dpow := γ
    dpow_null := by intro n x hx; exact dite_eq_right hx
    dpow_zero := by
      intro x hx
      apply sep
      intro i
      rw [val i 0 hx,map_one,(e i).dpow_zero ((mem x).mp hx i)]
    dpow_one := by
      intro x hx
      apply sep
      intro i
      rw [val i 1 hx,(e i).dpow_one ((mem x).mp hx i)]
    dpow_mem := inside
    dpow_add := by
      intro n x y hx hy
      apply sep
      intro i
      rw [val i n (J.add_mem hx hy),map_add,map_sum,
        (e i).dpow_add ((mem x).mp hx i) ((mem y).mp hy i)]
      apply Finset.sum_congr rfl
      intro t _
      rw [map_mul,val i _ hx,val i _ hy]
    dpow_mul := by
      intro n a x hx
      apply sep
      intro i
      rw [val i n (J.mul_mem_left a hx),map_mul,map_mul,map_pow,val i n hx]
      exact (e i).dpow_mul ((mem x).mp hx i)
    mul_dpow := by
      intro m n x hx
      apply sep
      intro i
      rw [map_mul,map_mul,map_natCast,val i m hx,val i n hx,val i (m+n) hx]
      exact (e i).mul_dpow ((mem x).mp hx i)
    dpow_comp := by
      intro m n x hn hx
      apply sep
      intro i
      rw [val i m (inside hn hx),val i n hx,map_mul,map_natCast,val i (m*n) hx]
      exact (e i).dpow_comp hn ((mem x).mp hx i) }
  refine ⟨d, fun i => ⟨Ideal.map_le_iff_le_comap.mpr ?_,fun {n} x hx => (val i n hx).symm⟩⟩
  intro x hx
  exact (mem x).mp hx i

#print axioms modelPD20
end Q484.CrystalFull

