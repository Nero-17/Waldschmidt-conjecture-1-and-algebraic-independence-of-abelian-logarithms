import Mathlib
namespace Q484.MixedSlots
open Finset
open scoped Classical
theorem threeShiftConsecutiveN6 {G B : Type} [AddCommGroup G] [Nonempty B]
    {E : B → Type} [∀ b, AddCommGroup (E b)]
    (π : ∀ b, G →+ E b) (t : G) {N p : ℕ} (hp : 0 < p) (hN : p^2 ≤ N)
    (order : ∀ b, addOrderOf (π b t) = N) (base : G) :
    ∃ sample : Finset G, sample = (range (p^2)).image (fun j => base + j • t) ∧
      sample.Nonempty ∧ sample.card = p^2 ∧
      ∀ b (x : G), Set.InjOn (fun z => π b (x+z)) (sample : Set G) := by
  have aux (b : B) {i j : ℕ} (hi : i < p^2) (hj : j < p^2)
      (e : i • π b t = j • π b t) : i = j := by
    have step (a c : ℕ) (hac : a ≤ c) (hc : c < p^2)
        (eq : a • π b t = c • π b t) : a = c := by
      have hz : (c-a) • π b t = 0 := by
        apply (add_left_inj (a • π b t)).mp
        rw [← add_smul, Nat.sub_add_cancel hac, zero_add, eq]
      have hd := (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz)
      rw [order b] at hd
      by_contra h
      have := Nat.le_of_dvd (by omega : 0 < c-a) hd
      omega
    rcases le_total i j with h|h
    · exact step i j h hj e
    · exact (step j i h hi e.symm).symm
  let f := fun j : ℕ => base + j • t
  have inj : Set.InjOn f (range (p^2) : Set ℕ) := by
    intro i hi j hj h
    obtain ⟨b⟩ := ‹Nonempty B›
    apply aux b (mem_range.mp hi) (mem_range.mp hj)
    simpa only [f,map_add,map_nsmul,add_right_inj] using congrArg (π b) h
  have hc : ((range (p^2)).image f).card = p^2 := (card_image_iff.mpr inj).trans (card_range _)
  refine ⟨_,rfl,card_pos.mp (by rw [hc]; exact pow_pos hp 2),hc,?_⟩
  intro b x y hy z hz h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  apply congrArg f
  apply aux b (mem_range.mp hi) (mem_range.mp hj)
  simpa only [map_add,map_nsmul,add_right_inj] using h
#print axioms threeShiftConsecutiveN6
end Q484.MixedSlots
