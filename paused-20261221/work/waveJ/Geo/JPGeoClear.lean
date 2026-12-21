import Q484.Corpet25.Model
namespace Q484.Main
variable {R : Type*} [CommRing R]
theorem JPGeoClear (π f : R) (s : Finset R)
    (h : ∀ g ∈ s, ∃ n : ℕ, π ^ n * g ∈ Ideal.span ({f} : Set R)) :
    ∃ n : ℕ, ∀ g ∈ s, π ^ n * g ∈ Ideal.span ({f} : Set R) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨m, hm⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨n, hn⟩ := ih (fun g hg => h g (Finset.mem_insert_of_mem hg))
    refine ⟨m + n, ?_⟩
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · rw [Nat.add_comm, pow_add, mul_assoc]
      exact Ideal.mul_mem_left _ _ hm
    · rw [pow_add, mul_assoc]
      exact Ideal.mul_mem_left _ _ (hn g hg)

theorem JPGeoClear_span (π f : R) (s : Finset R)
    (h : ∀ g ∈ s, ∃ n : ℕ, π ^ n * g ∈ Ideal.span ({f} : Set R)) :
    ∃ n : ℕ, ∀ g ∈ Ideal.span (↑s : Set R),
      π ^ n * g ∈ Ideal.span ({f} : Set R) := by
  obtain ⟨n, hn⟩ := JPGeoClear π f s h
  refine ⟨n, ?_⟩
  intro g hg
  change g ∈ Submodule.span R (↑s : Set R) at hg
  induction hg using Submodule.span_induction with
  | mem x hx => exact hn x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ hx
end Q484.Main
