import Q484.Mixed.Mark

namespace Q484.Mixed

theorem n15Mark {I A : Type*} [Finite I] [AddCommGroup A]
    (mark : I → A) (disk : I → AddSubgroup A)
    (localChoice : ∀ i, ∃ n : ℕ, 0 < n ∧ n • mark i ∈ disk i) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, d • mark i ∈ disk i ∧
      ∀ n : ℕ, d ∣ n → n • mark i ∈ disk i := by
  classical
  letI := Fintype.ofFinite I
  choose m hm hmem using localChoice
  let d := ∏ i, m i
  have allMultiples (i : I) (n : ℕ) (hn : d ∣ n) : n • mark i ∈ disk i := by
    have h : m i ∣ d := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    obtain ⟨t, rfl⟩ := dvd_trans h hn
    rw [Nat.mul_comm, mul_smul]
    exact (disk i).nsmul_mem (hmem i) t
  exact ⟨d, Finset.prod_pos (fun i _ => hm i),
    fun i => ⟨allMultiples i d dvd_rfl, allMultiples i⟩⟩

end Q484.Mixed
